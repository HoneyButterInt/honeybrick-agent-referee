# Honey Brick Agent Referee

© 2026 Honey Brick Studios. All rights reserved.

A sign-off gate for AI agent pipelines. Agents can build, test and ship work on their own; the referee stands between them and every gate, checks the evidence itself, and only lets work through when the tests really ran and a person approved it with a hardware security key. Python 3, standard library only.

Two phases:
- **Phase Zero: Referee Pre-Flight Check.** The referee is installed and proven before any work starts (gate `L0`). Done once per install: after you pull it down, the referee runs its full test suite (a couple of minutes) and a person signs off. It only reruns if the referee changes or is installed somewhere new.
- **Phase One: Referee In-Flight.** Each job you ask for gets its own gate, its targets locked by a human sign-off, and is checked until it's done. No setup check is needed per job.

## License

Public to read, not to use. You may not copy, change, run or share this code without written permission from Honey Brick Studios. See `LICENSE`.

One exception: `ed25519.py` is adapted from the example code in RFC 8032 and stays under the IETF Trust's Revised BSD License (notice in the file).
