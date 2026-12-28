#include <algorithm>
#include <cmath>
#include <cstdint>
#include <numeric>
#include <tuple>

#include "epilandscapes/core.hpp"
#include "union_find.hpp"

namespace epilandscapes {
namespace {
constexpr double kZero = 1e-12;  // bars no longer than this count as zero length
}

LowerStar h0_lower_star(const Matrix& d, const std::vector<double>& f, double delta) {
  const std::size_t n = f.size();
  std::vector<std::tuple<double, std::size_t, std::size_t>> edges;
  for (std::size_t i = 0; i < n; ++i)
    for (std::size_t j = 0; j < i; ++j)
      if (d(i, j) <= delta) edges.emplace_back(std::max(f[i], f[j]), i, j);
  std::sort(edges.begin(), edges.end());
  UnionFind uf(n);
  LowerStar out;
  int parts = static_cast<int>(n);
  for (const auto& [level, i, j] : edges) {
    auto a = uf.find(i), b = uf.find(j);
    if (a == b) continue;
    if (std::make_pair(f[a], a) > std::make_pair(f[b], b)) std::swap(a, b);
    if (level > f[b] + kZero) out.bars.push_back({f[b], level});  // the younger component dies
    uf.parent[b] = a;
    --parts;
  }
  out.components = parts;
  return out;
}

std::vector<Bar> h1_rips(const Matrix& d) {
  const std::size_t n = d.rows;
  std::vector<std::tuple<double, std::size_t, std::size_t>> edges;
  for (std::size_t i = 0; i < n; ++i)
    for (std::size_t j = 0; j < i; ++j) edges.emplace_back(d(i, j), i, j);
  std::sort(edges.begin(), edges.end());
  const std::size_t m = edges.size();
  std::vector<std::uint32_t> index(n * n, 0);
  UnionFind uf(n);
  std::size_t births = 0;
  for (std::size_t k = 0; k < m; ++k) {
    const auto i = std::get<1>(edges[k]), j = std::get<2>(edges[k]);
    index[i * n + j] = index[j * n + i] = static_cast<std::uint32_t>(k);
    const auto a = uf.find(i), b = uf.find(j);
    if (a == b)
      ++births;  // this edge closes a cycle
    else
      uf.parent[a] = b;
  }
  struct Triangle {
    std::uint32_t last, a, b, c;
  };
  std::vector<Triangle> tri;
  for (std::size_t i = 0; i < n; ++i)
    for (std::size_t j = i + 1; j < n; ++j)
      for (std::size_t k = j + 1; k < n; ++k) {
        const auto a = index[i * n + j], b = index[i * n + k], c = index[j * n + k];
        tri.push_back({std::max({a, b, c}), a, b, c});
      }
  std::sort(tri.begin(), tri.end(), [](const Triangle& x, const Triangle& y) {
    return std::tie(x.last, x.a, x.b, x.c) < std::tie(y.last, y.a, y.b, y.c);
  });
  const std::size_t words = (m + 63) / 64;
  std::vector<std::vector<std::uint64_t>> reduced(m);
  std::vector<std::uint64_t> col(words);
  std::vector<Bar> bars;
  std::size_t done = 0;
  for (const auto& t : tri) {
    if (done == births) break;
    std::fill(col.begin(), col.end(), 0);
    for (auto e : {t.a, t.b, t.c}) col[e / 64] ^= std::uint64_t{1} << (e % 64);
    std::size_t top = t.last / 64 + 1;
    while (true) {
      while (top > 0 && col[top - 1] == 0) --top;
      if (top == 0) break;
      const std::size_t pivot = (top - 1) * 64 + 63 - static_cast<std::size_t>(__builtin_clzll(col[top - 1]));
      if (reduced[pivot].empty()) {
        reduced[pivot] = col;
        ++done;
        const double b = std::get<0>(edges[pivot]), e = std::get<0>(edges[t.last]);
        if (e - b > kZero) bars.push_back({b, e});
        break;
      }
      for (std::size_t w = 0; w < top; ++w) col[w] ^= reduced[pivot][w];
    }
  }
  if (done != births) throw std::logic_error("Rips H1 reduction is incomplete");
  return bars;
}

double landscape_norm(const std::vector<Bar>& bars) {
  double s = 0;
  for (const auto& b : bars) s += std::pow(b.death - b.birth, 3);
  return std::sqrt(s / 12);
}

}  // namespace epilandscapes
