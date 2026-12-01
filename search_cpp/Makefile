CXX      ?= clang++
CXXFLAGS ?= -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic -pthread
LDFLAGS  ?= -pthread

.PHONY: all exact_search crt_hunter test clean

all: exact_search $(if $(wildcard crt_hunter.cpp),crt_hunter,)

exact_search: exact_search.cpp
	$(CXX) $(CXXFLAGS) -o exact_search exact_search.cpp $(LDFLAGS)

crt_hunter: crt_hunter.cpp
	$(CXX) $(CXXFLAGS) -o crt_hunter crt_hunter.cpp $(LDFLAGS)

test: exact_search
	./exact_search --self-test

clean:
	rm -f exact_search crt_hunter
