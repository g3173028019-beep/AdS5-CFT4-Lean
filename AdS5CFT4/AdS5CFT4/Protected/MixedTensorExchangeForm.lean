import AdS5CFT4.Protected.GravitonCurvature
import AdS5CFT4.Protected.MixedProcaExchangeForm
/-! Genuine mixed (2,p) massive spin-two inverse candidate, in the
original Poincaré frame. Independently supplied reduced quadratic
and cubic action: Arutyunov–Frolov hep-th/9912210v4 (2.17),(2.23).
The source includes the actual off-shell trace term, not a TT-only
projection. The metric candidate and Palatini connection are
differentiated in every coordinate before imposing the equation. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.MixedTensor
open Real Filter VectorExchange
open scoped Topology
abbrev pval(n:ℕ):ℝ:=(n:ℝ)+2
def hscale(n:ℕ)(a b:P)(x:P):ℝ:=
 -2*pval n*VectorExchange.Mixed.weight n a b x/((pval n+1)*(pval n+2)*Q a b)
def metric(n:ℕ)(a b:P):T2:=fun x i j=>hscale n a b x*D a b x i*D a b x j
lemma hreg(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(k:I):regular (hscale n a b) x k:=by
 unfold hscale regular
 exact ((((VectorExchange.Mixed.weight_deriv n hz ha hb k).differentiableAt).const_mul (-2*pval n)).div_const _)
lemma hgrad(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(k:I):
 fgrad (hscale n a b) x k=hscale n a b x*(pval n/2*N a b x k+(2-pval n)/2*D a b x k):=by
 have W:=VectorExchange.Mixed.weight_deriv n hz ha hb k
 have Dd:=((W.const_mul (-2*pval n)).div_const ((pval n+1)*(pval n+2)*Q a b)).deriv
 unfold fgrad dir hscale
 rw [Dd]
 unfold VectorExchange.Mixed.logarithmic N D pval
 by_cases hQ:Q a b=0
 · simp [hQ]
 · have A:(n:ℝ)+2+1≠0:=by positivity
   have B:(n:ℝ)+2+2≠0:=by positivity
   field_simp [hz.ne',hQ,A,B] <;>ring
lemma first_metric(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(k i j:I):
 d2 (metric n a b) x k i j=hscale n a b x*(
 ((pval n+2)/2*N a b x k+(2-pval n)/2*D a b x k)*D a b x i*D a b x j+
 D a b x k*(N a b x i*D a b x j+D a b x i*N a b x j)/2):=by
 have E:=((((hreg n hz ha hb k).hasDerivAt.mul (regD hz ha hb k i).hasDerivAt).mul (regD hz ha hb k j).hasDerivAt)).deriv
 change deriv (fun s=>hscale n a b (seg x k s)*D a b (seg x k s) i*D a b (seg x k s) j) 0=_ at E
 simp only [Pi.mul_apply,seg0] at E
 have A:=hgrad n hz ha hb k
 have B:=dD hz ha hb k i
 have C:=dD hz ha hb k j
 unfold d2 fgrad dcov dir at *
 unfold metric;rw [E]
 linear_combination (D a b x i*D a b x j)*A+(hscale n a b x*D a b x j)*B+(hscale n a b x*D a b x i)*C
def gamma(n:ℕ)(a b:P):T3:=fun x i j k=>
 (pval n+2)/4*tri (hscale n a b) (D a b) (N a b) (D a b) x i j k+
 (pval n+2)/4*tri (hscale n a b) (D a b) (D a b) (N a b) x i j k-
 pval n/4*tri (hscale n a b) (N a b) (D a b) (D a b) x i j k+
 (2-pval n)/4*tri (hscale n a b) (D a b) (D a b) (D a b) x i j k
theorem actual_palatini(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(i j k:I):
 connection (metric n a b) x i j k=gamma n a b x i j k:=by
 unfold connection gamma tri
 simp only [first_metric n hz ha hb]
 ring
lemma genuine_gamma(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(q i j k:I):
 d3 (connection (metric n a b)) x q i j k=d3 (gamma n a b) x q i j k:=by
 have C:∀ᶠ s in 𝓝 (0:ℝ),0<seg x q s 0:=(pD x q 0).continuousAt.eventually (by simpa using lt_mem_nhds hz)
 have E:(fun s=>connection (metric n a b) (seg x q s) i j k)=ᶠ[𝓝 0] fun s=>gamma n a b (seg x q s) i j k:=
   C.mono (fun _ hs=>actual_palatini n hs ha hb i j k)
 unfold d3 dir;rw [E.deriv_eq];simp_rw [actual_palatini n hz ha hb]
lemma gamma_derivative(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(q i j k:I):
 d3 (gamma n a b) x q i j k=
 (pval n+2)/4*d3 (tri (hscale n a b) (D a b) (N a b) (D a b)) x q i j k+
 (pval n+2)/4*d3 (tri (hscale n a b) (D a b) (D a b) (N a b)) x q i j k-
 pval n/4*d3 (tri (hscale n a b) (N a b) (D a b) (D a b)) x q i j k+
 (2-pval n)/4*d3 (tri (hscale n a b) (D a b) (D a b) (D a b)) x q i j k:=by
 have A:=triReg _ _ _ _ x q i j k (hreg n hz ha hb q) (regD hz ha hb q i) (regN hz ha hb q j) (regD hz ha hb q k)
 have B:=triReg _ _ _ _ x q i j k (hreg n hz ha hb q) (regD hz ha hb q i) (regD hz ha hb q j) (regN hz ha hb q k)
 have C:=triReg _ _ _ _ x q i j k (hreg n hz ha hb q) (regN hz ha hb q i) (regD hz ha hb q j) (regD hz ha hb q k)
 have DD':=triReg _ _ _ _ x q i j k (hreg n hz ha hb q) (regD hz ha hb q i) (regD hz ha hb q j) (regD hz ha hb q k)
 have E:=((((A.hasDerivAt.const_mul ((pval n+2)/4)).add (B.hasDerivAt.const_mul ((pval n+2)/4))).sub (C.hasDerivAt.const_mul (pval n/4))).add (DD'.hasDerivAt.const_mul ((2-pval n)/4))).deriv
 change deriv (fun s=>gamma n a b (seg x q s) i j k) 0=_ at E
 unfold d3 dir;rw [E]
 simp only [gamma]
 ring
end AdS5CFT4.Protected.Witten.Graviton.MixedTensor
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.actual_palatini
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.gamma_derivative
