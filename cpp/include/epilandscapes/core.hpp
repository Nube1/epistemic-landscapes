// Numerical kernels for the epistemic landscapes paper.
// Every function is deterministic. Random draws are made by the caller and passed in,
// so the C++ and Python implementations can be compared on identical inputs.
#pragma once
#include <cstddef>
#include <stdexcept>
#include <utility>
#include <vector>

namespace epilandscapes {

// Dense row-major matrix.
struct Matrix {
  std::size_t rows = 0, cols = 0;
  std::vector<double> a;
  Matrix() = default;
  Matrix(std::size_t r, std::size_t c, double fill = 0.0) : rows(r), cols(c), a(r * c, fill) {}
  double& operator()(std::size_t i, std::size_t j) { return a[i * cols + j]; }
  double operator()(std::size_t i, std::size_t j) const { return a[i * cols + j]; }
};

struct Bar {
  double birth, death;
};

// ---- geometry of a finite model dictionary (geometry.cpp)
Matrix hellinger(const Matrix& p, const Matrix& q);
std::vector<double> mst_edges(const Matrix& d);
Matrix minimax(const Matrix& d);
// Posterior-weighted component diversity, by the Kruskal merge identity.
double component_diversity(const Matrix& d, const std::vector<double>& w);

// ---- persistent homology (persistence.cpp)
struct LowerStar {
  std::vector<Bar> bars;
  int components = 0;
};
LowerStar h0_lower_star(const Matrix& d, const std::vector<double>& f, double delta);
// Positive-length degree-one bars of the full Rips filtration (mod 2, exact reduction).
std::vector<Bar> h1_rips(const Matrix& d);
double landscape_norm(const std::vector<Bar>& bars);
// ---- two-model feedback (feedback.cpp)
// Two-model expected-score feedback; rows are (epoch, h, p, w).
Matrix feedback_path(double a, double kappa, double lambda, double h0, double p0, int epochs);

}  // namespace epilandscapes
