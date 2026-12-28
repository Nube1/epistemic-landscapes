#include <algorithm>
#include <cmath>
#include <limits>
#include <numeric>

#include "epilandscapes/core.hpp"
#include "union_find.hpp"

namespace epilandscapes {

Matrix hellinger(const Matrix& p, const Matrix& q) {
  if (p.cols != q.cols) throw std::invalid_argument("laws must share an outcome space");
  Matrix d(p.rows, q.rows);
  for (std::size_t i = 0; i < p.rows; ++i)
    for (std::size_t j = 0; j < q.rows; ++j) {
      double s = 0;
      for (std::size_t k = 0; k < p.cols; ++k) {
        const double z = std::sqrt(p(i, k)) - std::sqrt(q(j, k));
        s += z * z;
      }
      d(i, j) = std::sqrt(s / 2);
    }
  return d;
}

std::vector<double> mst_edges(const Matrix& d) {
  const std::size_t n = d.rows;
  std::vector<double> out;
  if (n < 2) return out;
  std::vector<char> in(n, 0);
  std::vector<double> best(n);
  for (std::size_t j = 0; j < n; ++j) best[j] = d(0, j);
  in[0] = 1;
  for (std::size_t step = 1; step < n; ++step) {
    std::size_t arg = n;
    double low = std::numeric_limits<double>::infinity();
    for (std::size_t j = 0; j < n; ++j)
      if (!in[j] && best[j] < low) low = best[j], arg = j;
    if (arg == n) throw std::invalid_argument("distances must be finite");
    out.push_back(low);
    in[arg] = 1;
    for (std::size_t j = 0; j < n; ++j) best[j] = std::min(best[j], d(arg, j));
  }
  return out;
}

Matrix minimax(const Matrix& d) {
  Matrix u = d;
  const std::size_t n = d.rows;
  for (std::size_t k = 0; k < n; ++k)
    for (std::size_t i = 0; i < n; ++i)
      for (std::size_t j = 0; j < n; ++j) u(i, j) = std::min(u(i, j), std::max(u(i, k), u(k, j)));
  return u;
}

double component_diversity(const Matrix& d, const std::vector<double>& w) {
  const std::size_t n = d.rows;
  if (w.size() != n) throw std::invalid_argument("one weight per model is required");
  struct Edge {
    double e;
    std::size_t i, j;
  };
  std::vector<Edge> edges;
  for (std::size_t i = 0; i < n; ++i)
    for (std::size_t j = 0; j < i; ++j) edges.push_back({d(i, j), i, j});
  std::sort(edges.begin(), edges.end(), [](const Edge& x, const Edge& y) { return x.e < y.e; });
  UnionFind uf(n);
  std::vector<double> mass = w;
  double total = 0;
  for (const auto& z : edges) {
    const auto a = uf.find(z.i), b = uf.find(z.j);
    if (a == b) continue;
    total += 2 * z.e * mass[a] * mass[b];
    uf.parent[b] = a;
    mass[a] += mass[b];
  }
  return total;
}

}  // namespace epilandscapes
