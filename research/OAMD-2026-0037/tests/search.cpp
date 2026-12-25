// Exhaustive search for the largest p-singular families in GL_3(3), taken up to scalars.
// Compile: g++ -O2 -o search search.cpp     Run: ./search     (a few seconds)
//
// Vertices are the 3-singular matrices, up to scalars. Two are joined if their quotient is
// 3-singular. A largest family through 1 is 1 together with a largest clique. The search is
// branch and bound with a greedy colouring, and it lists all largest cliques.
#include <array>
#include <bitset>
#include <cstdio>
#include <map>
#include <utility>
#include <vector>

constexpr int Q = 3, MAXV = 2048;
using Matrix = std::array<int, 9>;
using Set = std::bitset<MAXV>;

Matrix multiply(const Matrix &a, const Matrix &b) {
  Matrix c{};
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) {
      int s = 0;
      for (int k = 0; k < 3; k++) s += a[3 * i + k] * b[3 * k + j];
      c[3 * i + j] = s % Q;
    }
  return c;
}

int determinant(const Matrix &m) {
  int d = m[0] * (m[4] * m[8] - m[5] * m[7]) - m[1] * (m[3] * m[8] - m[5] * m[6]) +
          m[2] * (m[3] * m[7] - m[4] * m[6]);
  return ((d % Q) + Q) % Q;
}

// The multiple whose first nonzero entry is 1. In the field with 3 elements 2 * 2 = 1.
Matrix normalise(Matrix m) {
  int k = 0;
  while (!m[k]) k++;
  int c = m[k];
  for (int &x : m) x = x * c % Q;
  return m;
}

const Matrix ONE = {1, 0, 0, 0, 1, 0, 0, 0, 1};
std::vector<Set> joined;
int best = 0;
long long count = 0, nodes = 0;

void search(Set candidates, int size) {
  nodes++;
  if (candidates.none()) {
    if (size > best) best = size, count = 0;
    if (size == best) count++;
    return;
  }
  // Colour classes are sets without joined pairs, so a clique has at most one vertex in each.
  std::vector<std::pair<int, int>> order;
  Set left = candidates;
  for (int colour = 1; left.any(); colour++) {
    Set room = left;
    for (int v = room._Find_first(); v < MAXV; v = room._Find_next(v)) {
      order.push_back({v, colour});
      left[v] = 0;
      room &= ~joined[v];
    }
  }
  for (int i = (int)order.size() - 1; i >= 0; i--) {
    auto [v, colour] = order[i];
    if (size + colour < best) return;
    search(candidates & joined[v], size + 1);
    candidates[v] = 0;
  }
}

int main() {
  std::vector<Matrix> group;
  for (int t = 1; t < 19683; t++) {
    Matrix m;
    for (int i = 0, s = t; i < 9; i++, s /= 3) m[i] = s % 3;
    if (determinant(m) && normalise(m) == m) group.push_back(m);
  }
  std::map<Matrix, bool> singular;
  std::vector<Matrix> vertices, inverses;
  for (const Matrix &g : group) {
    Matrix power = g, previous = ONE;
    int order = 1;
    while (power != ONE) {
      previous = power;
      power = normalise(multiply(power, g));
      order++;
    }
    singular[g] = order % 3 == 0;
    if (order % 3 == 0) vertices.push_back(g), inverses.push_back(previous);
  }
  int m = vertices.size();
  joined.resize(m);
  Set all;
  for (int i = 0; i < m; i++) {
    all[i] = 1;
    for (int j = 0; j < m; j++)
      if (i != j) joined[i][j] = singular[normalise(multiply(vertices[i], inverses[j]))];
  }
  search(all, 1);
  printf("GL_3(3) up to scalars: %zu elements, %d of them 3-singular\n", group.size(), m);
  printf("largest 3-singular family: %d members (Sylow 3-subgroup: 27)\n", best);
  printf("largest families that contain 1: %lld (Sylow 3-subgroups: 52); search nodes: %lld\n", count, nodes);
}
