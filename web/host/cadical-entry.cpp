// The entry point of the CaDiCaL program, for web-host.c. build-server.sh compiles CaDiCaL's
// cadical.cpp with `-Dmain=cadical_app_main`, so its `main` is this C++ function.
int cadical_app_main(int argc, char **argv);

extern "C" int lean_web_cadical_main(int argc, char **argv) { return cadical_app_main(argc, argv); }
