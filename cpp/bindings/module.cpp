#include <pybind11/numpy.h>
#include <pybind11/pybind11.h>
#include <pybind11/stl.h>

#include "epilandscapes/core.hpp"

namespace py = pybind11;
using namespace epilandscapes;
using Array = py::array_t<double, py::array::c_style | py::array::forcecast>;

static Matrix mat(const Array& x) {
  if (x.ndim() != 2) throw py::value_error("expected a two-dimensional array");
  Matrix m(x.shape(0), x.shape(1));
  std::copy(x.data(), x.data() + x.size(), m.a.begin());
  return m;
}
static Matrix square(const Array& x) {
  if (x.ndim() != 2 || x.shape(0) != x.shape(1)) throw py::value_error("expected a square matrix");
  return mat(x);
}
static Array arr(const Matrix& m) {
  Array x({m.rows, m.cols});
  std::copy(m.a.begin(), m.a.end(), x.mutable_data());
  return x;
}
static Array arr(const std::vector<Bar>& b) {
  Array x({b.size(), std::size_t{2}});
  for (std::size_t i = 0; i < b.size(); ++i) x.mutable_at(i, 0) = b[i].birth, x.mutable_at(i, 1) = b[i].death;
  return x;
}
template <class T>
static py::array_t<T> vec(const std::vector<T>& v) {
  return py::array_t<T>(v.size(), v.data());
}

PYBIND11_MODULE(_core, m) {
  m.doc() = "C++ kernels for the epistemic landscapes paper";
  m.def("hellinger", [](const Array& p, const Array& q) { return arr(hellinger(mat(p), mat(q))); });
  m.def("mst_edges", [](const Array& d) { return vec(mst_edges(square(d))); });
  m.def("minimax", [](const Array& d) { return arr(minimax(square(d))); });
  m.def("component_diversity",
        [](const Array& d, const std::vector<double>& w) { return component_diversity(square(d), w); });
  m.def("h0_lower_star", [](const Array& d, const std::vector<double>& f, double delta) {
    if (static_cast<std::size_t>(d.shape(0)) != f.size()) throw py::value_error("one level per vertex");
    const auto r = h0_lower_star(square(d), f, delta);
    return py::make_tuple(arr(r.bars), r.components);
  });
  m.def("h1_rips", [](const Array& d) { return arr(h1_rips(square(d))); });
  m.def("h1_landscape_norm", [](const Array& d) { return landscape_norm(h1_rips(square(d))); });
  m.def("feedback_path", [](double a, double k, double l, double h0, double p0, int n) {
    return arr(feedback_path(a, k, l, h0, p0, n));
  });
}
