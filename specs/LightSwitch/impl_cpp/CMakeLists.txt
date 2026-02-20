cmake_minimum_required(VERSION 3.14)
project(light_switch_cpp LANGUAGES CXX)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

add_library(light_switch src/light_switch.cpp)
target_include_directories(light_switch PUBLIC include)

add_executable(test_light_switch test/test_light_switch.cpp)
target_link_libraries(test_light_switch PRIVATE light_switch)
target_include_directories(test_light_switch PRIVATE /usr/local/include)

add_executable(test_light_switch_gen test/test_light_switch_gen.cpp)
target_link_libraries(test_light_switch_gen PRIVATE light_switch)
target_include_directories(test_light_switch_gen PRIVATE /usr/local/include)

enable_testing()
add_test(NAME light_switch_tests COMMAND test_light_switch)
add_test(NAME light_switch_gen_tests COMMAND test_light_switch_gen)
