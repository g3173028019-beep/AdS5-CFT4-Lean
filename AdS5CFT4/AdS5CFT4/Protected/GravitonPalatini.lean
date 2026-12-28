import AdS5CFT4.Protected.GravitonPairFrame
/-! # The linearized Levi--Civita connection of the rank-one metric perturbation
The field is not specified by a solved Einstein equation. Start from its
metric components, take three literal frame covariant derivatives in
the Palatini combination, and identify the resulting connection. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real Filter VectorExchange
open scoped Topology
abbrev T2:=P→I→I→ℝ
abbrev T3:=P→I→I→I→ℝ
def metric (a b:P) : T2:=fun p i j=>H a b p*D a b p i*D a b p j
def connection (h:T2) : T3:=fun p i j k=>(d2 h p j k i+d2 h p k i j-d2 h p i j k)/2
lemma firstMetric {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (k i j:I):
    d2 (metric a b) p k i j=H a b p*(2*N a b p k*D a b p i*D a b p j+
      D a b p k*(N a b p i*D a b p j+D a b p i*N a b p j)/2):=by
  have e:=((((regH hz ha hb k).hasDerivAt.mul (regD hz ha hb k i).hasDerivAt).mul (regD hz ha hb k j).hasDerivAt)).deriv
  change deriv (fun s=>H a b (seg p k s)*D a b (seg p k s) i*D a b (seg p k s) j) 0=_ at e
  simp only [Pi.mul_apply,seg0] at e
  have A:=dH hz ha hb k;have B:=dD hz ha hb k i;have C:=dD hz ha hb k j
  unfold d2 fgrad dcov dir at *;unfold metric;rw [e]
  linear_combination (D a b p i*D a b p j)*A+(H a b p*D a b p j)*B+(H a b p*D a b p i)*C

def tri (f:P→ℝ) (x y z:P→P) : T3:=fun p i j k=>f p*x p i*y p j*z p k
def sum3 (X Y Z:T3) : T3:=fun p i j k=>X p i j k+Y p i j k-Z p i j k/2
def gamma (a b:P):=sum3 (tri (H a b) (D a b) (N a b) (D a b))
  (tri (H a b) (D a b) (D a b) (N a b)) (tri (H a b) (N a b) (D a b) (D a b))
theorem palatini {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (i j k:I):
    connection (metric a b) p i j k=gamma a b p i j k:=by
  unfold connection gamma sum3 tri;simp_rw [firstMetric hz ha hb];ring

/-- Covariant derivative on all three lowered indices in the true AdS frame. -/
def d3 (F:T3) (p:P) (q i j k:I):=p 0*dir (fun w=>F w i j k) p q+
  del i 0*F p q j k-del q i*F p 0 j k+del j 0*F p i q k-del q j*F p i 0 k+
  del k 0*F p i j q-del q k*F p i j 0
theorem genuine {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (q i j k:I):
    d3 (connection (metric a b)) p q i j k=d3 (gamma a b) p q i j k:=by
  have C:∀ᶠ s in 𝓝 (0:ℝ),0<seg p q s 0:=(pD p q 0).continuousAt.eventually (by simpa using (lt_mem_nhds hz))
  have E:(fun s=>connection (metric a b) (seg p q s) i j k)=ᶠ[𝓝 0] fun s=>gamma a b (seg p q s) i j k:=
    C.mono (fun _ hs=>palatini hs ha hb i j k)
  unfold d3 dir;rw [E.deriv_eq];simp_rw [palatini hz ha hb]
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.genuine
