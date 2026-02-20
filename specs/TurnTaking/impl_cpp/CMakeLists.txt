cmake_minimum_required(VERSION 3.14)
project(turn_taking_cpp LANGUAGES CXX)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

add_library(turn_taking src/turn_taking.cpp)
target_include_directories(turn_taking PUBLIC include)

add_executable(test_turn_taking test/test_turn_taking.cpp)
target_link_libraries(test_turn_taking PRIVATE turn_taking)
target_include_directories(test_turn_taking PRIVATE /usr/local/include)

add_executable(test_turn_taking_gen test/test_turn_taking_gen.cpp)
target_link_libraries(test_turn_taking_gen PRIVATE turn_taking)
target_include_directories(test_turn_taking_gen PRIVATE /usr/local/include)

enable_testing()
add_test(NAME turn_taking_tests COMMAND test_turn_taking)
add_test(NAME turn_taking_gen_tests COMMAND test_turn_taking_gen)
