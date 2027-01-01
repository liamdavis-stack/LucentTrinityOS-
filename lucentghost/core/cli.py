import json
import sys

def print_output(data, as_json=False):
    if as_json:
        print(json.dumps(data, indent=2))
    else:
        if isinstance(data, dict):
            for k, v in data.items():
                print(f"{k}: {v}")
        else:
            print(data)

def read_stdin_if_needed(text_arg):
    if text_arg == "-":
        return sys.stdin.read().strip()
    return text_arg
