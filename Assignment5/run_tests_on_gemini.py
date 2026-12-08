"""Runs the 167 test cases of Assignment5_TestCases.docx against gemini_garage.py.

gemini_garage.py is used exactly as given. The Adapter below only builds the
sample data of Section 6 of the document with Gemini's own API and translates
names (D1, ZA, ...) to Gemini's objects; it does not change any behaviour.

    python run_tests_on_gemini.py
"""

import copy
import csv
import re
import sys
from dataclasses import dataclass
from typing import Dict, List, Optional, Set

import gemini_garage as G

OPEN, CLOSED = "Open", "Closed"


# ---------------------------------------------------------------------------
# adapter: the document's sample data, built with Gemini's API
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class State:
    door: Dict[str, str]
    opened_for: Dict[str, Optional[str]]
    at: Dict[str, Optional[str]]


class Refused(Exception):
    def __init__(self, message):
        super().__init__(message)
        self.message = message


class Adapter:
    def __init__(self):
        g = G.SmartParkingGarage("E")
        za, zb, zc = g.add_zone("ZA"), g.add_zone("ZB"), g.add_zone("ZC")
        a1, a2 = g.add_space("A1", za), g.add_space("A2", za)
        b1, b2 = g.add_space("B1", zb), g.add_space("B2", zb)
        p = {pid: g.create_permit(pid) for pid in ["P1", "P2", "P3", "P4"]}
        d1 = g.register_driver("D1", p["P1"], a1)
        d2 = g.register_driver("D2", p["P2"], a2)
        d3 = g.register_driver("D3", p["P3"], b1)
        g.init_state()
        self.g = g
        self.loc = {l.name: l for l in g.all_locations}
        self.drv = {"D1": d1, "D2": d2, "D3": d3}
        self.permit = p

    def _call(self, fn, *args):
        try:
            fn(*args)
        except G.GarageError as err:
            raise Refused(str(err))

    def open_door(self, d, l):
        self._call(self.g.open_door, self.drv[d], self.loc[l])

    def pass_through(self, d, l):
        self._call(self.g.pass_through, self.drv[d], self.loc[l])

    def leave(self, d):
        self._call(self.g.leave, self.drv[d])

    def state(self) -> State:
        return State({n: l.door.value for n, l in self.loc.items()},
                     {n: (l.opened_for.name if l.opened_for else None) for n, l in self.loc.items()},
                     {n: (d.at.name if d.at else None) for n, d in self.drv.items()})

    def permit_opens(self) -> Dict[str, Set[str]]:
        return {pid: {l.name for l in p.opens} for pid, p in self.permit.items()}

    def grants(self, d, l):
        return l in {x.name for x in self.drv[d].permit.opens}

    def is_parked(self, d):
        return self.g.parked(self.drv[d])


# which precondition of the document a Gemini error message corresponds to
MESSAGE_TO_PRE = [
    ("openDoor", r"is not a valid next stop", "C1"),
    ("openDoor", r"permit does not grant", "C2"),
    ("openDoor", r"is already open", "C3"),
    ("openDoor", r"already has a door open", "C4"),
    ("passThrough", r"is not open", "C1"),
    ("passThrough", r"was not opened for", "C2"),
    ("leave", r"must be parked", "C1"),
]


def reported_pre(op, message):
    for o, pattern, cid in MESSAGE_TO_PRE:
        if o == op and re.search(pattern, message):
            return cid
    return None


# ---------------------------------------------------------------------------
# checks taken from the specification (independent of any implementation)
# ---------------------------------------------------------------------------

def check_open_door(b, a, d, l):
    bad = set()
    if a.door[l] != OPEN: bad.add("C5")
    if a.opened_for[l] != d: bad.add("C6")
    if any(a.door[x] != b.door[x] for x in b.door if x != l): bad.add("C7")
    if any(a.opened_for[x] != b.opened_for[x] for x in b.door if x != l): bad.add("C8")
    if a.at != b.at: bad.add("C9")
    return bad


def check_pass_through(b, a, d, l):
    bad = set()
    if a.at[d] != l: bad.add("C3")
    if a.door[l] != CLOSED: bad.add("C4")
    if a.opened_for[l] is not None: bad.add("C5")
    if any(a.at[x] != b.at[x] for x in b.at if x != d): bad.add("C6")
    if any(a.door[x] != b.door[x] for x in b.door if x != l): bad.add("C7")
    if any(a.opened_for[x] != b.opened_for[x] for x in b.door if x != l): bad.add("C8")
    return bad


def check_leave(b, a, d):
    bad = set()
    if a.at[d] is not None: bad.add("C2")
    if any(a.at[x] != b.at[x] for x in b.at if x != d): bad.add("C3")
    if a.door != b.door: bad.add("C4")
    if a.opened_for != b.opened_for: bad.add("C5")
    return bad


def invariant_row(s, l):
    return {(True, True): "INV-01", (True, False): "INV-02", (False, True): "INV-03",
            (False, False): "INV-04"}[(s.door[l] == OPEN, s.opened_for[l] is not None)]


def s1_holds(ad, s):
    return all(s.opened_for[l] is not None and ad.grants(s.opened_for[l], l) for l in s.door if s.door[l] == OPEN)


def s2_holds(ad, s):
    return all(pos is None or ad.grants(d, pos) for d, pos in s.at.items())


def s3_holds(ad, s):
    spaces = [n for n, l in ad.loc.items() if isinstance(l, G.Space)]
    return all(sum(1 for pos in s.at.values() if pos == sp) <= 1 for sp in spaces)


def eventually_after(trace, trigger, goal):
    return all(any(goal(t) for t in trace[i:]) for i, s in enumerate(trace) if trigger(s))


# ---------------------------------------------------------------------------
# helpers to reach starting states with the operations themselves
# ---------------------------------------------------------------------------

ZONE = {"D1": "ZA", "D2": "ZA", "D3": "ZB"}
SPACE = {"D1": "A1", "D2": "A2", "D3": "B1"}


def at_entrance(ad, d):
    ad.open_door(d, "E"); ad.pass_through(d, "E")


def in_zone(ad, d):
    at_entrance(ad, d); ad.open_door(d, ZONE[d]); ad.pass_through(d, ZONE[d])


def parked(ad, d):
    in_zone(ad, d); ad.open_door(d, SPACE[d]); ad.pass_through(d, SPACE[d])


def combos(n):
    return [[((i >> k) & 1) == 0 for k in range(n - 1, -1, -1)] for i in range(2 ** n)]


def reduced(n, n_pre):
    return [r for r in combos(n) if all(r[:n_pre]) or all(r[n_pre:])]


def pattern(r):
    return "".join("T" if x else "F" for x in r)


def false_ids(r, start=0):
    return {"C%d" % (i + 1) for i, v in enumerate(r) if not v and i >= start}


def mutated(state, changes):
    s = copy.deepcopy(state)
    for c in changes:
        c(s)
    return s


TESTS = []   # (id, kind, function or None, note)


class NotApplicable(Exception):
    pass


def expect_refused(ad, op, request, expected):
    before = ad.state()
    try:
        request(ad)
    except Refused as err:
        assert ad.state() == before, "state changed although the request was refused"
        rep = reported_pre(op, err.message)
        assert rep in expected, "refused because %s, but that precondition is true here (%s)" % (rep, err.message)
        return "refused, reports %s only (false: %s)" % (rep, ", ".join(sorted(expected))) if len(expected) > 1 \
            else "refused, reports %s" % rep
    raise AssertionError("the request was accepted, expected it to be refused")


# ---------------------------------------------------------------------------
# 1. operations
# ---------------------------------------------------------------------------

def op_table(prefix, op, n, n_pre, tc1, spec_after, wrong, pre_false, infeasible, check):
    for i, r in enumerate(reduced(n, n_pre), start=1):
        tid = "%s%02d" % (prefix, i)
        if all(r[:n_pre]):
            bad = false_ids(r, n_pre)
            if not bad:
                TESTS.append((tid, "implementation", tc1, "repeated for D1, D2 and D3"))
            else:
                def outcome(bad=bad):
                    before, args, after = spec_after()
                    got = check(before, mutated(after, [wrong[c] for c in sorted(bad)]), *args)
                    assert got == bad, "check reported %s, expected %s" % (sorted(got), sorted(bad))
                TESTS.append((tid, "outcome check", outcome, ", ".join(sorted(bad)) + " false"))
        else:
            key = pattern(r[:n_pre])
            if key in infeasible:
                TESTS.append((tid, "infeasible", None, "combination cannot occur"))
            else:
                setup, request = pre_false[key]

                def run(setup=setup, request=request, expected=false_ids(r[:n_pre])):
                    ad = Adapter()
                    setup(ad)
                    return expect_refused(ad, op, request, expected)
                TESTS.append((tid, "implementation", run, ""))


def od_tc1():
    for d in ["D1", "D2", "D3"]:
        ad = Adapter(); b = ad.state(); ad.open_door(d, "E")
        assert check_open_door(b, ad.state(), d, "E") == set(), d


def od_after():
    b = Adapter().state()
    return b, ("D1", "E"), mutated(b, [lambda s: s.door.__setitem__("E", OPEN), lambda s: s.opened_for.__setitem__("E", "D1")])


OD_WRONG = {"C5": lambda s: s.door.__setitem__("E", CLOSED), "C6": lambda s: s.opened_for.__setitem__("E", None),
            "C7": lambda s: s.door.__setitem__("ZA", OPEN), "C8": lambda s: s.opened_for.__setitem__("ZB", "D3"),
            "C9": lambda s: s.at.__setitem__("D2", "E")}
OD_PRE = {
    "FTTT": (lambda a: None, lambda a: a.open_door("D1", "ZA")),
    "TFTT": (lambda a: at_entrance(a, "D1"), lambda a: a.open_door("D1", "ZB")),
    "TTFT": (lambda a: (at_entrance(a, "D1"), at_entrance(a, "D2"), a.open_door("D2", "ZA")), lambda a: a.open_door("D1", "ZA")),
    "FFTT": (lambda a: None, lambda a: a.open_door("D1", "ZB")),
    "FTFT": (lambda a: (at_entrance(a, "D2"), a.open_door("D2", "ZA")), lambda a: a.open_door("D1", "ZA")),
    "FTTF": (lambda a: a.open_door("D1", "E"), lambda a: a.open_door("D1", "A1")),
    "TFFT": (lambda a: (at_entrance(a, "D1"), at_entrance(a, "D3"), a.open_door("D3", "ZB")), lambda a: a.open_door("D1", "ZB")),
    "TFTF": (lambda a: (at_entrance(a, "D1"), a.open_door("D1", "ZA")), lambda a: a.open_door("D1", "ZB")),
    "TTFF": (lambda a: a.open_door("D1", "E"), lambda a: a.open_door("D1", "E")),
    "FFFT": (lambda a: (at_entrance(a, "D3"), a.open_door("D3", "ZB")), lambda a: a.open_door("D1", "ZB")),
    "FFTF": (lambda a: a.open_door("D1", "E"), lambda a: a.open_door("D1", "ZB")),
    "FTFF": (lambda a: (at_entrance(a, "D2"), a.open_door("D2", "ZA"), a.open_door("D1", "E")), lambda a: a.open_door("D1", "ZA")),
    "TFFF": (lambda a: (at_entrance(a, "D1"), at_entrance(a, "D3"), a.open_door("D1", "ZA"), a.open_door("D3", "ZB")), lambda a: a.open_door("D1", "ZB")),
    "FFFF": (lambda a: (at_entrance(a, "D3"), a.open_door("D3", "ZB"), a.open_door("D1", "E")), lambda a: a.open_door("D1", "ZB")),
}
op_table("OD-", "openDoor", 9, 4, od_tc1, od_after, OD_WRONG, OD_PRE, {"TTTF"}, check_open_door)


def pt_tc1():
    for d in ["D1", "D2", "D3"]:
        ad = Adapter(); ad.open_door(d, "E"); b = ad.state(); ad.pass_through(d, "E")
        assert check_pass_through(b, ad.state(), d, "E") == set(), d


def pt_after():
    ad = Adapter(); ad.open_door("D1", "E"); b = ad.state()
    return b, ("D1", "E"), mutated(b, [lambda s: s.at.__setitem__("D1", "E"), lambda s: s.door.__setitem__("E", CLOSED),
                                       lambda s: s.opened_for.__setitem__("E", None)])


PT_WRONG = {"C3": lambda s: s.at.__setitem__("D1", None), "C4": lambda s: s.door.__setitem__("E", OPEN),
            "C5": lambda s: s.opened_for.__setitem__("E", "D1"), "C6": lambda s: s.at.__setitem__("D2", "E"),
            "C7": lambda s: s.door.__setitem__("ZA", OPEN), "C8": lambda s: s.opened_for.__setitem__("ZB", "D3")}
PT_PRE = {"TF": (lambda a: a.open_door("D2", "E"), lambda a: a.pass_through("D1", "E")),
          "FF": (lambda a: None, lambda a: a.pass_through("D1", "E"))}
op_table("PT-", "passThrough", 8, 2, pt_tc1, pt_after, PT_WRONG, PT_PRE, {"FT"}, check_pass_through)


def le_tc1():
    for d in ["D1", "D2", "D3"]:
        ad = Adapter(); parked(ad, d); b = ad.state(); ad.leave(d)
        assert check_leave(b, ad.state(), d) == set(), d


def le_after():
    ad = Adapter(); parked(ad, "D1"); b = ad.state()
    return b, ("D1",), mutated(b, [lambda s: s.at.__setitem__("D1", None)])


LE_WRONG = {"C2": lambda s: s.at.__setitem__("D1", "A1"), "C3": lambda s: s.at.__setitem__("D2", "E"),
            "C4": lambda s: s.door.__setitem__("A1", OPEN), "C5": lambda s: s.opened_for.__setitem__("A2", "D2")}
LE_PRE = {"F": (lambda a: in_zone(a, "D1"), lambda a: a.leave("D1"))}
op_table("LE-", "leave", 5, 1, le_tc1, le_after, LE_WRONG, LE_PRE, set(), check_leave)


# ---------------------------------------------------------------------------
# 3. assertions
# ---------------------------------------------------------------------------

def add_not_evaluated(prefix, n, n_ante):
    for i, r in enumerate(reduced(n, n_ante), start=1):
        if not all(r[:n_ante]):
            TESTS.append(("%s%02d" % (prefix, i), "not evaluated", None, ", ".join(sorted(false_ids(r[:n_ante]))) + " false"))


def opens_two(opens, kind):
    return any(len(o & kind) > 1 for o in opens.values())


SPACES, ZONES = {"A1", "A2", "B1", "B2"}, {"ZA", "ZB", "ZC"}


def wrong_zone(opens):
    own = {"P1": "ZA", "P2": "ZA", "P3": "ZB"}
    return any(z != own[p] for p, o in opens.items() if p in own for z in o & ZONES)


def as_ok(kind_check):
    def run():
        assert not kind_check(Adapter().permit_opens())
    return run


def as_detect(kind_check, change):
    def run():
        opens = Adapter().permit_opens()
        change(opens)
        assert kind_check(opens), "the check did not report it"
    return run


for prefix, chk, change in [("AS1-", lambda o: opens_two(o, SPACES), lambda o: o["P1"].add("A2")),
                            ("AS2-", lambda o: opens_two(o, ZONES), lambda o: o["P1"].add("ZB")),
                            ("AS3-", wrong_zone, lambda o: (o["P3"].discard("ZB"), o["P3"].add("ZA")))]:
    TESTS.append((prefix + "01", "implementation", as_ok(chk), "permits of the sample data"))
    TESTS.append((prefix + "02", "outcome check", as_detect(chk, change), "C3 false"))
    add_not_evaluated(prefix, 3, 2)


def iv_ops():
    out = []
    ad = Adapter(); b = ad.state(); ad.open_door("D1", "E"); out.append(("OD-01", b, ad.state()))
    ad = Adapter(); ad.open_door("D1", "E"); b = ad.state(); ad.pass_through("D1", "E"); out.append(("PT-01", b, ad.state()))
    ad = Adapter(); parked(ad, "D1"); b = ad.state(); ad.leave("D1"); out.append(("LE-01", b, ad.state()))
    return {o: (b, a) for o, b, a in out}


EXP_01 = {"OD-01": (set(), {"E"}), "PT-01": ({"E"}, set()), "LE-01": (set(), set())}


def iv_test(op_id, row):
    def run():
        b, a = iv_ops()[op_id]
        gb = {l for l in b.door if invariant_row(b, l) == row}
        ga = {l for l in a.door if invariant_row(a, l) == row}
        if row in ("INV-02", "INV-03"):
            assert not gb and not ga, "%s before %s after %s" % (row, sorted(gb), sorted(ga))
        else:
            eb, ea = EXP_01[op_id]
            if row == "INV-04":
                eb, ea = set(b.door) - eb, set(a.door) - ea
            assert (gb, ga) == (eb, ea), "%s before %s after %s" % (row, sorted(gb), sorted(ga))
    return run


n = 1
for op_id in ["OD-01", "PT-01", "LE-01"]:
    for row in ["INV-01", "INV-02", "INV-03", "INV-04"]:
        TESTS.append(("IV-%02d" % n, "implementation", iv_test(op_id, row), "%s x %s" % (op_id, row)))
        n += 1
TESTS.append(("INV-05", "not evaluated", None, "C1 false"))


def attempt(ad, request):
    try:
        request(ad)
    except Refused:
        pass


def s1_01():
    ad = Adapter(); ad.open_door("D1", "E"); s = ad.state()
    assert s.door["E"] == OPEN and s.opened_for["E"] == "D1" and s1_holds(ad, s)


def s1_02():
    ad = Adapter(); at_entrance(ad, "D1"); attempt(ad, lambda a: a.open_door("D1", "ZB"))
    assert ad.state().door["ZB"] == CLOSED, "ZB became Open for D1"
    assert s1_holds(ad, ad.state())


def s2_01():
    ad = Adapter(); ad.open_door("D1", "E"); ad.pass_through("D1", "E")
    assert ad.state().at["D1"] == "E" and s2_holds(ad, ad.state())


def s2_02():
    ad = Adapter(); at_entrance(ad, "D2"); at_entrance(ad, "D3"); ad.open_door("D3", "ZB")
    attempt(ad, lambda a: a.pass_through("D2", "ZB"))
    assert ad.state().at["D2"] != "ZB", "D2 ended up in ZB"
    assert s2_holds(ad, ad.state())


def s3_01():
    ad = Adapter(); in_zone(ad, "D1"); ad.open_door("D1", "A1"); ad.pass_through("D1", "A1")
    assert [d for d, p in ad.state().at.items() if p == "A1"] == ["D1"] and s3_holds(ad, ad.state())


def s3_02():
    ad = Adapter(); parked(ad, "D1"); in_zone(ad, "D2"); attempt(ad, lambda a: a.pass_through("D2", "A1"))
    assert ad.state().at["D2"] != "A1", "D2 ended up in A1"
    assert s3_holds(ad, ad.state())


TESTS += [("S1-01", "implementation", s1_01, "openDoor"), ("S1-02", "implementation", s1_02, "openDoor")]
add_not_evaluated("S1-", 3, 2)
TESTS += [("S2-01", "implementation", s2_01, "passThrough"), ("S2-02", "implementation", s2_02, "passThrough")]
add_not_evaluated("S2-", 2, 1)
TESTS += [("S3-01", "implementation", s3_01, "passThrough into a space"), ("S3-02", "implementation", s3_02, "passThrough into a space")]
add_not_evaluated("S3-", 2, 1)


def l1_trace():
    ad = Adapter(); tr = [ad.state()]
    for op, l in [("o", "E"), ("p", "E"), ("o", "ZA"), ("p", "ZA"), ("o", "A1"), ("p", "A1")]:
        (ad.open_door if op == "o" else ad.pass_through)("D1", l); tr.append(ad.state())
    return tr


def l2_trace():
    ad = Adapter(); tr = [ad.state()]
    ad.open_door("D1", "E"); tr.append(ad.state())
    ad.pass_through("D1", "E"); tr.append(ad.state())
    return tr


at_e, parked_d1 = (lambda s: s.at["D1"] == "E"), (lambda s: s.at["D1"] == "A1")
e_open, e_closed = (lambda s: s.door["E"] == OPEN), (lambda s: s.door["E"] == CLOSED)


def l1_01(): assert eventually_after(l1_trace(), at_e, parked_d1)
def l1_02(): assert not eventually_after(l1_trace()[:3], at_e, parked_d1), "the check did not report it"
def l2_01(): assert eventually_after(l2_trace(), e_open, e_closed)
def l2_02(): assert not eventually_after(l2_trace()[:2], e_open, e_closed), "the check did not report it"


TESTS += [("L1-01", "implementation", l1_01, "D1 enters and parks"), ("L1-02", "outcome check", l1_02, "C3 false")]
add_not_evaluated("L1-", 3, 2)
TESTS += [("L2-01", "implementation", l2_01, "E opens and closes"), ("L2-02", "outcome check", l2_02, "C3 false")]
add_not_evaluated("L2-", 3, 2)


# ---------------------------------------------------------------------------
# 4. facts: GarageStructure, checked at set-up
# ---------------------------------------------------------------------------
# Gemini's set-up is: build the garage with its API, then call
# check_garage_policy() and check_invariants_and_safety() (as its run_demo does).
# "Detected" = any GarageError or AssertionError during that set-up.

def fa_test(r):
    def run():
        false = false_ids(r)
        if "C1" in false:
            raise NotApplicable("C1 (a second entrance that is not the garage's) cannot be set up: "
                                "SmartParkingGarage has exactly one entrance attribute and no list of entrances")
        notes = []
        try:
            g = G.SmartParkingGarage("E")
            za, zb, zc = g.add_zone("ZA"), g.add_zone("ZB"), g.add_zone("ZC")
            a1, a2 = g.add_space("A1", za), g.add_space("A2", za)
            b1, b2 = g.add_space("B1", zb), g.add_space("B2", zb)
            if "C2" in false:
                zd = G.Zone("ZD")                 # a zone that is not one of the garage's zones
                notes.append("ZD made outside the garage; giving it a space via add_space")
                g.add_space("X1", zd)
            if "C3" in false:
                a1.zone = zb                       # A1's zone is ZB, but ZA's space list contains A1
                notes.append("A1.zone set to ZB directly (the API keeps spaces = ~zone itself)")
            p = {pid: g.create_permit(pid) for pid in ["P1", "P2", "P3", "P4"]}
            g.register_driver("D1", p["P1"], a1)
            g.register_driver("D2", p["P2"], a2)
            g.register_driver("D3", p["P3"], b1)
            g.init_state()
            g.check_garage_policy()
            g.check_invariants_and_safety()
        except (G.GarageError, AssertionError) as err:
            assert false, "a valid structure was rejected: %s" % err
            return "detected: %s%s" % (err, " [" + "; ".join(notes) + "]" if notes else "")
        assert not false, "not detected [%s]" % "; ".join(notes)
        return "valid structure accepted"
    return run


for i, r in enumerate(combos(3), start=1):
    TESTS.append(("FA-%02d" % i, "implementation", fa_test(r), ""))


# ---------------------------------------------------------------------------
# run
# ---------------------------------------------------------------------------

def main():
    rows = []
    for tid, kind, fn, note in TESTS:
        if fn is None:
            rows.append((tid, kind, "NOT RUN" if kind == "infeasible" else "NOT EVALUATED", note))
            continue
        try:
            detail = fn() or note
            rows.append((tid, kind, "PASS", detail))
        except NotApplicable as err:
            rows.append((tid, kind, "NOT APPLICABLE", str(err)))
        except AssertionError as err:
            rows.append((tid, kind, "FAIL", str(err)))
        except Exception as err:
            rows.append((tid, kind, "FAIL", "%s: %s" % (type(err).__name__, err)))

    for r in rows:
        print("%-8s %-15s %-15s %s" % r)
    print()
    for kind in ["implementation", "outcome check", "infeasible", "not evaluated"]:
        c = {}
        for r in rows:
            if r[1] == kind:
                c[r[2]] = c.get(r[2], 0) + 1
        print("%-15s %3d   %s" % (kind, sum(c.values()), ", ".join("%d %s" % (v, k) for k, v in sorted(c.items()))))
    cases = [r for r in rows if r[1] != "not evaluated"]
    tally = {}
    for r in cases:
        tally[r[2]] = tally.get(r[2], 0) + 1
    print("\n%d test cases: %s" % (len(cases), ", ".join("%d %s" % (v, k) for k, v in sorted(tally.items()))))
    with open("gemini_test_results.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["id", "kind", "result", "detail"])
        w.writerows(rows)


if __name__ == "__main__":
    main()
