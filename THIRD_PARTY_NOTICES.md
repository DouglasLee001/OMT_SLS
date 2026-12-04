# Third-party components

The project ships a single MICA-OMT implementation and the dependencies needed to run and rebuild it. Third-party version numbers identify dependencies, not alternate MICA-OMT solvers.

| Component | Shipped material | Notice |
| --- | --- | --- |
| Z3 | Public API headers and the fixed project SDK library | [MIT license](licenses/Z3-MIT.txt); the SDK contains existing project patches |
| SoPlex | Public headers and static coefficient-solver library | [Apache 2.0](licenses/SoPlex-Apache-2.0.txt) |
| Boost | Header dependencies used when rebuilding SoPlex integration | [Copyright and license notices](licenses/Boost-copyright.txt) |
| GMP | Headers, linker libraries and runtime libraries | [LGPL 3](licenses/LGPL-3.txt), [GPL 3](licenses/GPL-3.txt) |
| GCC runtime | libstdc++ and libgcc runtime libraries | [Copyright and exception notices](licenses/GCC-runtime-copyright.txt) |
| LIPIcs template | Paper class and style files | [Template license](paper/template/LICENSE.md) |

Dependency content hashes are recorded in `dependencies.lock.json`. No new license for the project's own source code is inferred from these third-party licenses.
