#include <cmath>

#include "epilandscapes/core.hpp"

namespace epilandscapes {

Matrix feedback_path(double a, double kappa, double lambda, double h0, double p0, int epochs) {
  const double c = std::log((1 - a) / a), beta = 0.5 - a;
  Matrix m(epochs + 1, 4);
  double h = h0, p = p0;
  for (int t = 0; t <= epochs; ++t) {
    m(t, 0) = t, m(t, 1) = h, m(t, 2) = p, m(t, 3) = 1 / (1 + std::exp(-h));
    const double nh = (1 - kappa) * h + c * (2 * p - 1);
    p = (1 - lambda) * p + lambda * (0.5 - beta * std::tanh(h / 2));
    h = nh;
  }
  return m;
}

}  // namespace epilandscapes
