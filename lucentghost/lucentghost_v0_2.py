import lucentghost as v0_1
from glassbit import run_glassbit


def open_module(name):
    """Run a module's own menu, or say which of its files is missing."""
    try:
        module = __import__(name)
    except ModuleNotFoundError as e:
        print(f"{name} cannot start: the file '{e.name}' is not in this repository.")
        return
    module.main()

def banner():
    print("=" * 54)
    print("LUCENTGHOST v0.2".center(54))
    print("=" * 54)

def main():
    v0_1.init_db()
    while True:
        banner()
        print("[1] Map Randomizer: 777")
        print("[2] Map Randomizer: 12-14-17-21")
        print("[3] List WADs")
        print("[4] HillGenPro receipt demo")
        print("[5] Empyrean Winter: Anathema")
        print("[6] Lucent-C")
        print("[7] TempleBuilderPlus")
        print("[8] GlassBitToolKit")
        print("[0] Exit")
        choice = input("Select: ").strip()

        if choice == "1":
            v0_1.rand777()
        elif choice == "2":
            v0_1.pantheon()
        elif choice == "3":
            v0_1.wad_list()
        elif choice == "4":
            open_module("hillgenpro")
        elif choice == "5":
            v0_1.anathema()
        elif choice == "6":
            v0_1.lucent_c()
        elif choice == "7":
            open_module("templebuilderplus")
        elif choice == "8":
            run_glassbit()
        elif choice == "0":
            print("Exiting LucentGhost.")
            break
        else:
            print("Invalid choice.")
        print()

if __name__ == "__main__":
    main()
