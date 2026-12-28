// Dependency-free checks against values that can be worked out by hand.
#include <cmath>
#include <cstdio>
#include <vector>

#include "epilandscapes/core.hpp"

using namespace epilandscapes;
static int failures = 0;
static void near(const char* name, double got, double want, double tol = 1e-12) {
  if (std::abs(got - want) <= tol) return;
  std::printf("FAIL %s: got %.15g, want %.15g\n", name, got, want);
  ++failures;
}
static Matrix make(std::size_t n, std::vector<double> v) {
  Matrix m(n, v.size() / n);
  m.a = std::move(v);
  return m;
}

int main() {
  const double r2 = std::sqrt(2.0);
  // A unit square has one loop, born at the side length and filled at the diagonal.
  const auto sq = make(4, {0, 1, r2, 1, 1, 0, 1, r2, r2, 1, 0, 1, 1, r2, 1, 0});
  const auto bars = h1_rips(sq);
  near("square loops", bars.size(), 1);
  near("square loop length", bars.at(0).death - bars.at(0).birth, r2 - 1);
  near("square landscape", landscape_norm(bars), std::sqrt(std::pow(r2 - 1, 3) / 12));

  // Points on a line never form a loop.
  const std::size_t n = 9;
  Matrix line(n, n);
  for (std::size_t i = 0; i < n; ++i)
    for (std::size_t j = 0; j < n; ++j) line(i, j) = std::abs(double(i * i) - double(j * j)) / 7;
  near("line loops", h1_rips(line).size(), 0);

  // Two laws: diversity is 2 p q d.
  const auto d = hellinger(make(2, {.9, .1, .2, .8}), make(2, {.9, .1, .2, .8}));
  near("two-law diversity", component_diversity(d, {.45, .55}), 2 * .45 * .55 * d(0, 1));

  const auto ls = h0_lower_star(make(3, {0, .2, .4, .2, 0, .2, .4, .2, 0}), {0, .5, .1}, .21);
  near("lower-star bars", ls.bars.size(), 1);
  near("lower-star birth", ls.bars.at(0).birth, .1);
  near("lower-star death", ls.bars.at(0).death, .5);

  // The fixed point of the feedback map stays where it is.
  const auto path = feedback_path(.05, .2, .2, 0, .5, 10);
  near("feedback log odds", path(10, 1), 0);
  near("feedback probability", path(10, 2), .5);
  if (!failures) std::puts("all C++ checks passed");
  return failures != 0;
}
