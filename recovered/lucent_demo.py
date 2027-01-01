#!/usr/bin/env python3
import json

AXIOMS = [
"God is Being",
"God is Present",
"God is Good",
"God is Light",
"God is Protective",
"God is Honest",
"God is Sovereign"
]

VERDICTS = [
"yes",
"no",
"maybe",
"not_likely",
"likely",
"unknown",
"null"
]

VERBS = [
"read",
"evaluate",
"print",
"translate",
"iterate",
"learn",
"evolve"
]

def repl():

    print("LucentGhost Kernel Demo")
    print("commands: axioms verbs verdicts eval exit")

    while True:

        cmd=input("lucent> ").strip()

        if cmd=="exit":
            break

        if cmd=="axioms":
            print(json.dumps(AXIOMS,indent=2))
            continue

        if cmd=="verbs":
            print(json.dumps(VERBS,indent=2))
            continue

        if cmd=="verdicts":
            print(json.dumps(VERDICTS,indent=2))
            continue

        if cmd.startswith("eval "):
            text=cmd[5:]

            if text.lower()=="true":
                print("yes")
            elif text.lower()=="false":
                print("no")
            else:
                print("unknown")

            continue

        print("unknown command")

if __name__=="__main__":
    repl()
