# Smart Parking Garage – Assignment 5 (CS 5/7326 Formal Methods and AI)

Source code for Assignment 5: the Alloy 6 specification, the Python implementation of it,
and the test runner that applies the 167 test cases of `Assignment5_TestCases.docx` to it.

| File | What it is | Written by |
|---|---|---|
| `Assignment5.als` | the Alloy 6 specification (open it in the Alloy Analyzer to run its checks) | me; behaviour part with Claude Code |
| `gemini_garage.py` | the implementation of the specification | Google Gemini (unchanged) |
| `run_tests_on_gemini.py` | runs every test case against `gemini_garage.py` | Claude Code |
| `gemini_test_results.csv` | the result of every test case from the last run | output of the runner |

## Running it

Python 3.8 or newer, standard library only – nothing to install or compile.

```
python gemini_garage.py           # Gemini's own demonstration
python run_tests_on_gemini.py     # all test cases; prints one line each, writes gemini_test_results.csv
```

The runner uses `gemini_garage.py` exactly as given. Its adapter only builds the sample
garage of the test-case document with Gemini's own methods and translates names such as
D1 and ZA into Gemini's objects.

## Result (8 December 2026, Python 3.11.9)

167 test cases: 160 PASS, 1 FAIL (FA-02), 4 NOT APPLICABLE (FA-05 – FA-08), 2 NOT RUN
(OD-33, PT-66: combinations that cannot occur). The report explains the failure and the
test cases that could not be set up.
