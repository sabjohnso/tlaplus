cmake_minimum_required(VERSION 3.14)
project(die_hard_cpp LANGUAGES CXX)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

add_library(die_hard src/die_hard.cpp)
target_include_directories(die_hard PUBLIC include)

add_executable(test_die_hard test/test_die_hard.cpp)
target_link_libraries(test_die_hard PRIVATE die_hard)
target_include_directories(test_die_hard PRIVATE /usr/local/include)

add_executable(test_die_hard_gen test/test_die_hard_gen.cpp)
target_link_libraries(test_die_hard_gen PRIVATE die_hard)
target_include_directories(test_die_hard_gen PRIVATE /usr/local/include)

enable_testing()
add_test(NAME die_hard_tests COMMAND test_die_hard)
add_test(NAME die_hard_gen_tests COMMAND test_die_hard_gen)
