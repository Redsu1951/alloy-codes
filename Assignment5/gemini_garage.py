"""
Smart Parking Garage — Python implementation of the Alloy 6 specification (Assignment 5).
"""

from __future__ import annotations
from enum import Enum
from typing import Dict, List, Optional, Set


class DoorState(Enum):
    OPEN = "Open"
    CLOSED = "Closed"


class GarageError(Exception):
    """Raised when a precondition, policy, or structural rule is violated."""


# =====================================================================
# STATIC STRUCTURE & STATEFUL ENTITIES
# =====================================================================

class Location:
    """Abstract base for Entrance, Zone, and Space."""

    def __init__(self, name: str) -> None:
        self.name: str = name
        self.door: DoorState = DoorState.CLOSED
        self.opened_for: Optional[Driver] = None

    def __repr__(self) -> str:
        return f"{self.__class__.__name__}({self.name!r}, door={self.door.value})"


class Entrance(Location):
    """The single main automated entry gate into the garage."""


class Zone(Location):
    """A parking zone containing a set of spaces."""

    def __init__(self, name: str) -> None:
        super().__init__(name)
        self.spaces: Set[Space] = set()


class Space(Location):
    """An individual parking space belonging to exactly one zone."""

    def __init__(self, name: str, zone: Zone) -> None:
        super().__init__(name)
        self.zone: Zone = zone
        # Maintains GarageStructure fact: spaces = ~zone
        zone.spaces.add(self)


class Permit:
    """An electronic RFID permit granting access to a set of locations."""

    def __init__(self, permit_id: str) -> None:
        self.permit_id: str = permit_id
        self.opens: Set[Location] = set()

    def __repr__(self) -> str:
        locs = ", ".join(sorted(l.name for l in self.opens))
        return f"Permit({self.permit_id!r}, opens={{{locs}}})"


class Driver:
    """A driver assigned one permit and one space. `at=None` means outside."""

    def __init__(self, name: str, permit: Permit, space: Space) -> None:
        self.name: str = name
        self.permit: Permit = permit
        self.space: Space = space
        self.at: Optional[Location] = None

    def __repr__(self) -> str:
        loc = self.at.name if self.at else "Outside"
        return f"Driver({self.name!r}, at={loc!r})"


# =====================================================================
# GARAGE SYSTEM (POLICY + BEHAVIOUR)
# =====================================================================

class SmartParkingGarage:
    """
    Models the SmartParkingGarage Alloy 6 specification:
      - GarageStructure & GaragePolicy (Assignment 2)
      - Transitions: open_door, pass_through, leave, stutter (Assignment 5)
      - Invariants & Safety/Liveness verification helpers
    """

    def __init__(self, entrance_name: str = "MainEntrance") -> None:
        self.entrance: Entrance = Entrance(entrance_name)
        self.zones: Set[Zone] = set()
        self.spaces: Set[Space] = set()
        self.permits: Set[Permit] = set()
        self.drivers: Set[Driver] = set()

    # -----------------------------------------------------------------
    # Setup & Policy Enforcement
    # -----------------------------------------------------------------

    def add_zone(self, name: str) -> Zone:
        zone = Zone(name)
        self.zones.add(zone)
        return zone

    def add_space(self, name: str, zone: Zone) -> Space:
        if zone not in self.zones:
            raise GarageError(f"Zone {zone.name!r} does not belong to this garage.")
        space = Space(name, zone)
        self.spaces.add(space)
        return space

    def create_permit(self, permit_id: str) -> Permit:
        """Creates an unassigned permit (opens nothing per UnassignedPermitPolicy)."""
        permit = Permit(permit_id)
        self.permits.add(permit)
        return permit

    def register_driver(self, name: str, permit: Permit, space: Space) -> Driver:
        """
        Registers a driver while enforcing:
          - UniqueSpaceAssignments
          - DriverPermitPolicy
        """
        if space not in self.spaces:
            raise GarageError(f"Space {space.name!r} does not belong to this garage.")
        if permit not in self.permits:
            raise GarageError(f"Permit {permit.permit_id!r} is not registered in this garage.")

        # UniqueSpaceAssignments: no two drivers share a space
        if any(d.space == space for d in self.drivers):
            raise GarageError(f"Space {space.name!r} is already assigned to another driver.")

        # Each permit belongs to at most one driver
        if any(d.permit == permit for d in self.drivers):
            raise GarageError(f"Permit {permit.permit_id!r} is already assigned to another driver.")

        # DriverPermitPolicy: opens = entrance + space.zone + space
        permit.opens = {self.entrance, space.zone, space}

        driver = Driver(name, permit, space)
        self.drivers.add(driver)
        return driver

    @property
    def all_locations(self) -> Set[Location]:
        return {self.entrance} | self.zones | self.spaces

    def init_state(self) -> None:
        """
        Alloy `pred init`:
        Everyone is outside (`at = None`), every door is Closed, no `openedFor`.
        """
        for d in self.drivers:
            d.at = None
        for loc in self.all_locations:
            loc.door = DoorState.CLOSED
            loc.opened_for = None

    # -----------------------------------------------------------------
    # Helper Functions / Predicates
    # -----------------------------------------------------------------

    def next_stops(self, driver: Driver) -> Set[Location]:
        """
        Alloy `fun nextStops[d: Driver]`:
          - outside     -> {entrance}
          - at entrance -> all zones
          - in a zone   -> spaces in that zone
          - in a space  -> empty set
        """
        if driver.at is None:
            return {self.entrance}
        if isinstance(driver.at, Entrance):
            return set(self.zones)
        if isinstance(driver.at, Zone):
            return set(driver.at.spaces)
        return set()

    def parked(self, driver: Driver) -> bool:
        """Alloy `pred parked[d: Driver]`."""
        return driver.at == driver.space

    def pending(self, driver: Driver) -> bool:
        """
        Alloy `pred pending[d: Driver]`:
        Driver has a door open for them, or is inside but not yet parked.
        """
        has_open_door = any(loc.opened_for == driver for loc in self.all_locations)
        inside_not_parked = (driver.at is not None) and (not self.parked(driver))
        return has_open_door or inside_not_parked

    # -----------------------------------------------------------------
    # State Transitions (Behaviour)
    # -----------------------------------------------------------------

    def open_door(self, driver: Driver, location: Location) -> None:
        """Alloy `pred openDoor[d: Driver, l: Location]`."""
        if driver not in self.drivers:
            raise GarageError(f"Unknown driver: {driver.name!r}")
        if location not in self.all_locations:
            raise GarageError(f"Unknown location: {location.name!r}")

        # Preconditions
        if location not in self.next_stops(driver):
            raise GarageError(
                f"{location.name!r} is not a valid next stop for {driver.name!r} "
                f"(currently at {driver.at.name if driver.at else 'Outside'})."
            )
        if location not in driver.permit.opens:
            raise GarageError(
                f"{driver.name!r}'s permit does not grant access to {location.name!r}."
            )
        if location.door != DoorState.CLOSED:
            raise GarageError(f"Door at {location.name!r} is already open.")
        if any(loc.opened_for == driver for loc in self.all_locations):
            raise GarageError(f"{driver.name!r} already has a door open.")

        # Postconditions
        location.door = DoorState.OPEN
        location.opened_for = driver

    def pass_through(self, driver: Driver, location: Location) -> None:
        """Alloy `pred passThrough[d: Driver, l: Location]`."""
        if driver not in self.drivers:
            raise GarageError(f"Unknown driver: {driver.name!r}")
        if location not in self.all_locations:
            raise GarageError(f"Unknown location: {location.name!r}")

        # Preconditions
        if location.door != DoorState.OPEN:
            raise GarageError(f"Door at {location.name!r} is not open.")
        if location.opened_for != driver:
            raise GarageError(f"Door at {location.name!r} was not opened for {driver.name!r}.")

        # Postconditions
        driver.at = location
        location.door = DoorState.CLOSED
        location.opened_for = None

    def leave(self, driver: Driver) -> None:
        """Alloy `pred leave[d: Driver]`."""
        if driver not in self.drivers:
            raise GarageError(f"Unknown driver: {driver.name!r}")

        # Precondition
        if not self.parked(driver):
            raise GarageError(f"{driver.name!r} must be parked in their space to leave.")

        # Postcondition
        driver.at = None

    def stutter(self) -> None:
        """Alloy `pred stutter`: no state changes."""
        return None

    def advance_pending_driver(self, driver: Driver) -> bool:
        """
        Makes one valid progress step for a pending driver (models Fairness).
        Returns True if a step was taken, False if the driver is not pending or blocked.
        """
        # 1. If a door is already open for this driver, pass through it
        for loc in self.all_locations:
            if loc.door == DoorState.OPEN and loc.opened_for == driver:
                self.pass_through(driver, loc)
                return True

        # 2. Otherwise, if inside and not parked, open the next permitted door
        if driver.at is not None and not self.parked(driver):
            for nxt in self.next_stops(driver):
                if nxt in driver.permit.opens and nxt.door == DoorState.CLOSED:
                    self.open_door(driver, nxt)
                    return True

        return False

    # -----------------------------------------------------------------
    # Policy, Invariant, and Safety Property Checks
    # -----------------------------------------------------------------

    def check_garage_policy(self) -> None:
        """Verifies GaragePolicy (Assignment 2) and its assertions."""
        # UniqueSpaceAssignments
        assigned_spaces = [d.space for d in self.drivers]
        assert len(assigned_spaces) == len(set(assigned_spaces)), "Duplicate space assignment!"

        # DriverPermitPolicy
        for d in self.drivers:
            expected = {self.entrance, d.space.zone, d.space}
            assert d.permit.opens == expected, f"Permit policy violated for {d.name}"

        # UnassignedPermitPolicy
        assigned_permits = {d.permit for d in self.drivers}
        for p in self.permits:
            if p not in assigned_permits:
                assert len(p.opens) == 0, f"Unassigned permit {p.permit_id} opens locations!"

    def check_invariants_and_safety(self) -> None:
        """
        Verifies:
          - DoorStateConsistent
          - S1: DoorOpensOnlyForPermitHolder
          - S2: DriverOnlyWherePermitted
          - S3: NoTwoDriversInSameSpace
        """
        # DoorStateConsistent & S1
        for loc in self.all_locations:
            if loc.door == DoorState.OPEN:
                assert loc.opened_for is not None, f"Open door {loc.name} has no opened_for!"
                assert loc in loc.opened_for.permit.opens, (
                    f"S1 violated: {loc.name} opened for unauthorized driver {loc.opened_for.name}"
                )
            else:
                assert loc.opened_for is None, f"Closed door {loc.name} still has opened_for!"

        # S2: DriverOnlyWherePermitted
        for d in self.drivers:
            if d.at is not None:
                assert d.at in d.permit.opens, (
                    f"S2 violated: {d.name} is at unauthorized location {d.at.name}"
                )

        # S3: NoTwoDriversInSameSpace
        for s in self.spaces:
            occupants = [d for d in self.drivers if d.at == s]
            assert len(occupants) <= 1, f"S3 violated: multiple drivers in {s.name}"


# =====================================================================
# EXECUTABLE DEMO (Matches Alloy `run` scenarios)
# =====================================================================

def run_demo() -> None:
    garage = SmartParkingGarage("MainGate")
    z1 = garage.add_zone("ZoneA")
    z2 = garage.add_zone("ZoneB")
    s1 = garage.add_space("A1", z1)
    s2 = garage.add_space("A2", z1)
    s3 = garage.add_space("B1", z2)

    p1 = garage.create_permit("P1")
    p2 = garage.create_permit("P2")
    _unused = garage.create_permit("P_UNASSIGNED")

    d1 = garage.register_driver("Alice", p1, s1)
    d2 = garage.register_driver("Bob", p2, s2)

    garage.init_state()
    garage.check_garage_policy()
    garage.check_invariants_and_safety()

    print("--- Scenario 1: ParkThenLeave (Alice) ---")
    for loc in (garage.entrance, z1, s1):
        garage.open_door(d1, loc)
        garage.check_invariants_and_safety()
        garage.pass_through(d1, loc)
        garage.check_invariants_and_safety()
        print(f"Alice moved to: {d1.at.name}")

    assert garage.parked(d1)
    garage.leave(d1)
    garage.check_invariants_and_safety()
    print(f"Alice left. Current location: {d1.at}")

    print("\n--- Scenario 2: TwoDriversParkInSameZone (Alice & Bob in ZoneA) ---")
    # Both enter through the main gate, then advance fairly until parked
    garage.open_door(d1, garage.entrance)
    garage.pass_through(d1, garage.entrance)
    garage.open_door(d2, garage.entrance)
    garage.pass_through(d2, garage.entrance)

    while garage.pending(d1) or garage.pending(d2):
        garage.advance_pending_driver(d1)
        garage.check_invariants_and_safety()
        garage.advance_pending_driver(d2)
        garage.check_invariants_and_safety()

    assert garage.parked(d1) and garage.parked(d2)
    print(f"Final states: {d1}, {d2}")
    print("All policy, invariant, and safety checks passed.")


if __name__ == "__main__":
    run_demo()
