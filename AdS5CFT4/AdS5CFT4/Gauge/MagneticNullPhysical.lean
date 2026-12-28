import AdS5CFT4.Gauge.MagneticNullRicci

/-! Bind the proved finite-index Ricci contraction to actual ordinary
metric derivatives and the original Christoffel definition for a
global smooth ρ-profile. The only hypotheses are genuine radial jets
and P,W positivity. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull

structure Fields where
  p : ℝ→ℝ
  w : ℝ→ℝ
  h : ℝ→ℝ
  A : ℝ→ℝ
  V : ℝ→ℝ
  d : ℝ→ℝ
  a : ℝ→ℝ
  b : ℝ→ℝ
  dd : ℝ→ℝ
  hp : ∀ r,0<p r
  hw : ∀ r,0<w r
  dp : ∀ r,HasDerivAt p (2*A r*p r) r
  dw : ∀ r,HasDerivAt w (2*V r*w r) r
  dh : ∀ r,HasDerivAt h (d r) r
  dA : ∀ r,HasDerivAt A (a r) r
  dV : ∀ r,HasDerivAt V (b r) r
  dD : ∀ r,HasDerivAt d (dd r) r

def gfield (Q:Fields) (r:ℝ) : I→I→ℝ := metric5 (Q.p r) (Q.w r) (Q.h r)
def gifield (Q:Fields) (r:ℝ) : I→I→ℝ := inverse5 (Q.p r) (Q.w r) (Q.h r)

def pder (i:I) (T:ℝ→ℝ) (r:ℝ):ℝ:=match i with
  | .inl _=>deriv T r
  | .inr _=>0

def Gamma (Q:Fields) (r:ℝ) (k i j:I):ℝ:=
  ∑ l:I,gifield Q r k l/2*
    (pder i (fun t=>gfield Q t l j) r+
     pder j (fun t=>gfield Q t l i) r-
     pder l (fun t=>gfield Q t i j) r)

def kfield (Q:Fields) (r:ℝ):Matrix S S ℝ :=
  K (Q.p r) (Q.w r) (Q.h r) (Q.A r) (Q.V r) (Q.d r)
def mfield (Q:Fields) (r:ℝ):Matrix S S ℝ := mix (Q.A r) (Q.V r) (Q.d r)
def kjfield (Q:Fields) (r:ℝ):Matrix S S ℝ :=
  Kjet (Q.p r) (Q.w r) (Q.h r) (Q.A r) (Q.V r) (Q.d r) (Q.a r) (Q.b r) (Q.dd r)
def mjfield (Q:Fields) (r:ℝ):Matrix S S ℝ := mix (Q.a r) (Q.b r) (Q.dd r)

theorem actual_pder (Q:Fields) (r:ℝ) (a i j:I) :
    pder a (fun t=>gfield Q t i j) r=metricD (kfield Q r) a i j := by
  cases a with
  | inl z =>
    cases z
    exact (original_metricD rfl rfl rfl (Q.dp r) (Q.dw r) (Q.dh r) i j).deriv
  | inr i => cases i <;>rfl

theorem gamma_actual (Q:Fields) (r:ℝ) (k i j:I) :
    Gamma Q r k i j=conn (kfield Q r) (mfield Q r) k i j := by
  unfold Gamma gifield
  simp_rw [actual_pder]
  change rawGamma (Q.p r) (Q.w r) (Q.h r) (kfield Q r) k i j=_
  rw [actual_connection]
  unfold kfield mfield
  rw [actual_mixed (Q.hp r) (Q.hw r)]

theorem kj_actual (Q:Fields) (r:ℝ) (i j:S) :
    HasDerivAt (fun t=>kfield Q t i j) (kjfield Q r i j) r :=
  actual_K_jet rfl rfl rfl rfl rfl rfl (Q.dp r) (Q.dw r) (Q.dh r)
    (Q.dA r) (Q.dV r) (Q.dD r) i j

theorem mj_actual (Q:Fields) (r:ℝ) (i j:S) :
    HasDerivAt (fun t=>mfield Q t i j) (mjfield Q r i j) r := by
  rcases i with i|i <;>rcases j with j|j
  · fin_cases i <;>fin_cases j <;>norm_num [mfield,mjfield,mix]
    · exact Q.dA r
    · exact hasDerivAt_const r (0:ℝ)
    · exact (Q.dD r).div_const 2
    · exact Q.dA r
  · simp [mfield,mjfield,mix]; exact hasDerivAt_const r (0:ℝ)
  · simp [mfield,mjfield,mix]; exact hasDerivAt_const r (0:ℝ)
  · by_cases h:i=j
    · simpa [mfield,mjfield,mix,h] using Q.dV r
    · simp [mfield,mjfield,mix,h]; exact hasDerivAt_const r (0:ℝ)

theorem gamma_jet (Q:Fields) (r:ℝ) (k i j:I) :
    HasDerivAt (fun t=>Gamma Q t k i j) (conn (kjfield Q r) (mjfield Q r) k i j) r := by
  have H:=conn_jet (kj_actual Q r) (mj_actual Q r) k i j
  exact H.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>gamma_actual Q t k i j)

def Ricci (Q:Fields) (r:ℝ) (i j:I):ℝ :=
  ∑ k:I,(pder k (fun t=>Gamma Q t k i j) r-
    pder j (fun t=>Gamma Q t k i k) r+
    ∑ l:I,(Gamma Q r k k l*Gamma Q r l i j-Gamma Q r k j l*Gamma Q r l i k))

theorem derivative_gamma (Q:Fields) (r:ℝ) (s k i j:I) :
    pder s (fun t=>Gamma Q t k i j) r=dconn (kjfield Q r) (mjfield Q r) s k i j := by
  cases s with
  | inl s=>cases s; exact (gamma_jet Q r k i j).deriv
  | inr s=>rfl

theorem actual_Ricci (Q:Fields) (r:ℝ) (i j:I):
    Ricci Q r i j=R (Q.p r) (Q.w r) (Q.h r) (Q.A r) (Q.V r) (Q.d r)
      (Q.a r) (Q.b r) (Q.dd r) i j := by
  unfold Ricci
  simp_rw [derivative_gamma,gamma_actual]
  rfl

#print axioms gamma_actual
#print axioms gamma_jet
#print axioms actual_Ricci
end AdS5CFT4.Gauge.MagneticNull
