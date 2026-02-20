cmake_minimum_required(VERSION 3.14)
project(disruptor_cpp LANGUAGES CXX)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

add_library(disruptor src/disruptor.cpp)
target_include_directories(disruptor PUBLIC include)

add_executable(test_disruptor test/test_disruptor.cpp)
target_link_libraries(test_disruptor PRIVATE disruptor)
target_include_directories(test_disruptor PRIVATE /usr/local/include)

add_executable(test_disruptor_gen test/test_disruptor_gen.cpp)
target_link_libraries(test_disruptor_gen PRIVATE disruptor)
target_include_directories(test_disruptor_gen PRIVATE /usr/local/include)

enable_testing()
add_test(NAME disruptor_tests COMMAND test_disruptor)
add_test(NAME disruptor_gen_tests COMMAND test_disruptor_gen)
