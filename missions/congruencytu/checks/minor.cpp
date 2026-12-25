// Minor test for binary matroids: the C++ version of bm.minors_in for one target.
#include <algorithm>
#include <set>
#include <vector>
using std::vector;

namespace {
struct Search {
    int r, n;              // rank and size of the target
    const int *due_count;  // due_count[i]: non-basis elements fixed once basis image i is chosen
    const int *due_masks;
    std::set<vector<int>> seen;

    vector<int> elems;
    vector<char> in_es, used, span_in;
    vector<int> span, img;

    bool embed(int i) {
        if (i == r) return true;
        int off = 0;
        for (int a = 0; a < i; a++) off += due_count[a];
        for (int b : elems) {
            if (span_in[b] || used[b]) continue;
            img[i] = b;
            used[b] = 1;
            int marked = 0;
            bool ok = true;
            for (; marked < due_count[i]; marked++) {
                int m = due_masks[off + marked], v = 0;
                for (int j = 0; j <= i; j++)
                    if (m >> j & 1) v ^= img[j];
                if (!in_es[v] || used[v]) { ok = false; break; }
                used[v] = 1;
            }
            if (ok) {
                size_t len = span.size();
                for (size_t s = 0; s < len; s++) {
                    int v = span[s] ^ b;
                    span.push_back(v);
                    span_in[v] = 1;
                }
                bool res = embed(i + 1);
                while (span.size() > len) { span_in[span.back()] = 0; span.pop_back(); }
                if (res) { clear_used(i, off, marked); return true; }
            }
            clear_used(i, off, marked);
        }
        return false;
    }
    void clear_used(int i, int off, int marked) {
        for (int c = 0; c < marked; c++) {
            int m = due_masks[off + c], v = 0;
            for (int j = 0; j <= i; j++)
                if (m >> j & 1) v ^= img[j];
            used[v] = 0;
        }
        used[img[i]] = 0;
    }

    static int rank_of(const vector<int> &vs) {
        int basis[32] = {0}, rk = 0;
        for (int v : vs)
            while (v) {
                int h = 31 - __builtin_clz(v);
                if (basis[h]) v ^= basis[h];
                else { basis[h] = v; rk++; break; }
            }
        return rk;
    }

    bool test(const vector<int> &cols) {
        vector<int> s;
        for (int v : cols) if (v) s.push_back(v);
        std::sort(s.begin(), s.end());
        s.erase(std::unique(s.begin(), s.end()), s.end());
        if ((int)s.size() < n || !seen.insert(s).second || rank_of(s) < r) return false;
        elems = s;
        int top = 0;
        for (int v : s) top |= v;
        int size = 1 << (32 - __builtin_clz(top));
        in_es.assign(size, 0);
        used.assign(size, 0);
        span_in.assign(size, 0);
        for (int v : s) in_es[v] = 1;
        span.assign(1, 0);
        span_in[0] = 1;
        img.assign(r, 0);
        return embed(0);
    }

    // contract k more elements, chosen among positions >= start
    bool contract(const vector<int> &cols, int start, int k) {
        if (k == 0) return test(cols);
        for (size_t i = start; i + k <= cols.size(); i++) {
            int v = cols[i];
            if (!v) continue;  // dependent on the earlier choices
            int h = 31 - __builtin_clz(v);
            vector<int> next(cols);
            for (int &x : next)
                if (x >> h & 1) x ^= v;
            if (contract(next, i + 1, k - 1)) return true;
        }
        return false;
    }
};
}

extern "C" int has_minor(const int *cols, int m, int r, int n, const int *due_count,
                         const int *due_masks) {
    Search s;
    s.r = r;
    s.n = n;
    s.due_count = due_count;
    s.due_masks = due_masks;
    vector<int> c(cols, cols + m);
    int k = Search::rank_of(c) - r;
    return k >= 0 && s.contract(c, 0, k);
}

// 3-connectivity: r(X) + r(E - X) - r(E) >= min(2, |X|) for all X with |X| <= |E| / 2.
extern "C" int three_connected(const int *cols, int m) {
    vector<int> all(cols, cols + m), x, y;
    int r = Search::rank_of(all);
    for (long mask = 1; mask < (1L << m); mask++) {
        int k = __builtin_popcountl(mask);
        if (k > m / 2) continue;
        x.clear();
        y.clear();
        for (int i = 0; i < m; i++) (mask >> i & 1 ? x : y).push_back(cols[i]);
        if (Search::rank_of(x) + Search::rank_of(y) - r < (k < 2 ? k : 2)) return 0;
    }
    return 1;
}
