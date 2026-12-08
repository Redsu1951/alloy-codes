// Smart Parking Garage - Assignment 5
//
// This is my smart parking garage from Assignment 2, with behaviour added on
// top. Assignment 2 only described how the garage is set up. Here doors open
// and close and drivers move through the garage over time, which lets the
// model have liveness properties as well as safety properties.
//
// The first half of the file is the Assignment 2 model. The only new things
// in it are the door states (Open, Closed) and the fields that change over
// time (the ones marked "var"). The second half, from "BEHAVIOUR" down, is new.
//
// AI use: I used Google Gemini as a study tool for Assignment 2 (to understand
// how relations work in both directions and to tidy the syntax). I wrote the
// behaviour part with help from Claude Code.
module SmartParkingGarage

// a door is either open or closed
abstract sig DoorState {}
one sig Open, Closed extends DoorState {}

// a location is any place a permit can open: the entrance, a zone or a space.
// each one has its own door. the door can open and close over time, and while
// it is open we remember which driver it was opened for.
abstract sig Location {
  var door: one DoorState,
  var openedFor: lone Driver
}

// the main gate of the garage
sig Entrance extends Location {}

// a zone has a set of spaces in it
sig Zone extends Location {
  spaces: set Space
}

// a space belongs to exactly one zone. a space does not have to be
// given to anyone, so some spaces can stay empty.
sig Space extends Location {
  zone: one Zone
}

// every driver has one permit and one space.
// "at" is where the driver is right now. if it is empty, the driver is outside.
sig Driver {
  permit: one Permit,
  space: one Space,
  var at: lone Location
}

// a permit opens the locations in its "opens" set
sig Permit {
  opens: set Location
}

// there is one garage. it has one entrance and some zones.
one sig Garage {
  entrance: one Entrance,
  zones: some Zone
}

// how the garage is put together:
//  - the garage's entrance is the only entrance
//  - every zone belongs to the garage
//  - a zone's list of spaces matches the zone each space says it is in
fact GarageStructure {
  Entrance = Garage.entrance
  all z: Zone | z in Garage.zones
  spaces = ~zone
}

// no two drivers get the same space
pred UniqueSpaceAssignments {
  all disj d1, d2: Driver | d1.space != d2.space
}

// a driver's permit opens three things: the entrance, the zone their space
// is in, and their own space. nothing else.
pred DriverPermitPolicy {
  all d: Driver |
    d.permit.opens = Garage.entrance + d.space.zone + d.space
}

// a permit that no driver has opens nothing
pred UnassignedPermitPolicy {
  all p: Permit |
    p not in Driver.permit implies no p.opens
}

// all three rules together
pred GaragePolicy {
  UniqueSpaceAssignments
  DriverPermitPolicy
  UnassignedPermitPolicy
}


run GaragePolicy for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit

// a permit never opens two different spaces
assert NoPermitOpensMultipleSpaces {
  GaragePolicy implies
    all p: Permit, disj s1, s2: Space |
      s1 in p.opens implies s2 not in p.opens
}

// a permit never opens two different zones
assert NoPermitOpensMultipleZones {
  GaragePolicy implies
    all p: Permit, disj z1, z2: Zone |
      z1 in p.opens implies z2 not in p.opens
}

// a driver's permit never opens a zone other than the one their space is in
assert NoDriverAccessesWrongZone {
  GaragePolicy implies
    all d: Driver, z: Zone |
      z in d.permit.opens implies z = d.space.zone
}

check NoPermitOpensMultipleSpaces for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit
check NoPermitOpensMultipleZones for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit
check NoDriverAccessesWrongZone for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit


// =====================================================================
// BEHAVIOUR (new for Assignment 5)
// =====================================================================
// A driver comes in from outside, goes through the main gate, then their
// zone's gate, then the door of their own space. At each door they show
// their permit, and the door only opens if the permit allows that place.
// They drive through and the door closes behind them. A parked driver can
// leave through the exit lane, which needs no permit.

// the places a driver can go next, depending on where they are now:
//   outside          -> the entrance
//   at the entrance  -> any zone (the permit decides which one opens)
//   in a zone        -> any space in that zone (the permit decides again)
//   in a space       -> nowhere, they are parked
fun nextStops[d: Driver]: set Location {
  no d.at implies Garage.entrance
  else (d.at in Entrance implies Zone
  else (d.at in Zone implies d.at.spaces
  else none))
}

// the driver is in their own space
pred parked[d: Driver] { d.at = d.space }

// the start: everyone is outside and every door is closed
pred init {
  no at
  all l: Location | l.door = Closed
  no openedFor
}

// a driver shows their permit at a door and the door opens for them
pred openDoor[d: Driver, l: Location] {
  // before: all of these must be true
  l in nextStops[d]                 // it is the next door on their way
  l in d.permit.opens               // their permit opens this place
  l.door = Closed                   // the door is closed right now
  d not in Location.openedFor       // no other door is already open for them
  // after: the door is open, for this driver
  l.door' = Open
  l.openedFor' = d
  // nothing else changes
  all x: Location - l | x.door' = x.door and x.openedFor' = x.openedFor
  all x: Driver | x.at' = x.at
}

// the driver goes through the door that was opened for them, and it closes
pred passThrough[d: Driver, l: Location] {
  // before: the door is open, and it was opened for this driver
  l.door = Open
  l.openedFor = d
  // after: the driver is on the other side and the door is closed again
  d.at' = l
  l.door' = Closed
  no l.openedFor'
  // nothing else changes
  all x: Driver - d | x.at' = x.at
  all x: Location - l | x.door' = x.door and x.openedFor' = x.openedFor
}

// a parked driver leaves the garage through the exit lane
pred leave[d: Driver] {
  // before: the driver is parked in their own space
  parked[d]
  // after: the driver is outside
  no d.at'
  // nothing else changes
  all x: Driver - d | x.at' = x.at
  all x: Location | x.door' = x.door and x.openedFor' = x.openedFor
}

// a step where nothing happens
pred stutter {
  at' = at
  door' = door
  openedFor' = openedFor
}

// a driver still has something to do if a door is open for them,
// or if they are inside the garage but not parked yet
pred pending[d: Driver] {
  d in Location.openedFor or (some d.at and not parked[d])
}

// the driver makes a move: a door opens for them, or they go through one.
// (this looks at what changes instead of calling openDoor and passThrough.
// it means the same thing, but the analyzer runs much faster this way.)
pred progress[d: Driver] {
  (d not in Location.openedFor and d in Location.openedFor') or
  d.at' != d.at
}

// fairness: a driver who still has something to do does not just stop
// forever, sooner or later they make a move. without this a driver could
// stand at an open door forever, and no liveness property could ever hold.
// (same idea as elevatorDoesItsJob in Assignment 4)
pred Fairness {
  all d: Driver | always (pending[d] implies eventually progress[d])
}

// everything the garage can do: it follows the Assignment 2 rules, it starts
// in the start state, and every step is one of the actions above (or nothing)
pred Behaviour {
  GaragePolicy
  init
  always (
    (some d: Driver, l: Location | openDoor[d, l]) or
    (some d: Driver, l: Location | passThrough[d, l]) or
    (some d: Driver | leave[d]) or
    stutter
  )
}

// the full system is the behaviour plus fairness.
// safety is checked with Behaviour only, because it has to hold even when
// drivers stop moving. liveness needs fairness, so it uses SystemDynamics.
pred SystemDynamics {
  Behaviour
  Fairness
}

// ---------------------------------------------------------------------
// invariant
// ---------------------------------------------------------------------

// a door is open exactly when it has been opened for some driver
assert DoorStateConsistent {
  Behaviour implies
    always (all l: Location | l.door = Open iff one l.openedFor)
}

// ---------------------------------------------------------------------
// safety properties (something bad never happens)
// ---------------------------------------------------------------------

// S1: a door only opens for a driver whose permit allows that place
assert DoorOpensOnlyForPermitHolder {
  Behaviour implies
    always (all l: Location | l.door = Open implies l in l.openedFor.permit.opens)
}

// S2: a driver is never in a place their permit does not allow
// (so never in someone else's zone or someone else's space)
assert DriverOnlyWherePermitted {
  Behaviour implies
    always (all d: Driver | d.at in d.permit.opens)
}

// S3: two drivers are never parked in the same space
// (there is at most one driver in each space)
assert NoTwoDriversInSameSpace {
  Behaviour implies
    always (all s: Space | lone at.s)
}

// ---------------------------------------------------------------------
// liveness properties (something good happens eventually)
// ---------------------------------------------------------------------

// L1: a driver who has come in through the main gate ends up parked in
// their own space

assert EnteredDriverEventuallyParks {
  SystemDynamics implies
    all d: Driver | always (d.at = Garage.entrance implies eventually parked[d])
}

// L2: a door that opens always closes again at some point
assert OpenDoorEventuallyCloses {
  SystemDynamics implies
    all l: Location | always (l.door = Open implies eventually l.door = Closed)
}

check DoorStateConsistent for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit, 1..15 steps
check DoorOpensOnlyForPermitHolder for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit, 1..15 steps
check DriverOnlyWherePermitted for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit, 1..15 steps
check NoTwoDriversInSameSpace for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit, 1..15 steps
check EnteredDriverEventuallyParks for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit, 1..15 steps
check OpenDoorEventuallyCloses for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit, 1..15 steps

// ---------------------------------------------------------------------
// runs (these show the behaviour can really happen, so the checks above
// are not passing just because nothing is possible)
// ---------------------------------------------------------------------

run SystemDynamics for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit, 1..15 steps

// a driver drives all the way into their space and then leaves again
run ParkThenLeave {
  SystemDynamics
  some d: Driver | eventually (parked[d] and after no d.at)
} for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit, 1..15 steps

// two drivers whose spaces are in the same zone both end up parked
run TwoDriversParkInSameZone {
  SystemDynamics
  some disj d1, d2: Driver |
    d1.space.zone = d2.space.zone and eventually (parked[d1] and parked[d2])
} for 3 Zone, 4 Space, 3 Driver, 1 Garage, 1 Entrance, 3 Permit, 1..15 steps
