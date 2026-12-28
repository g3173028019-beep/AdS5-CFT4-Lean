import AdS5CFT4.Gauge.MagneticNullMetric

/-! The actual proper-radial block connection and Ricci contraction.
No homogeneous Einstein equation is imposed as a definition.
All four slice indices contribute to the genuine five-dimensional
Ricci tensor even though the null wave lives in the u,v block. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Matrix
abbrev I:=Unit⊕S

def metric5 (P W h:ℝ):I→I→ℝ
  | .inl _,.inl _=>1
  | .inr i,.inr j=>q P W h i j
  | _,_=>0

def inverse5 (P W h:ℝ):I→I→ℝ
  | .inl _,.inl _=>1
  | .inr i,.inr j=>qi P W h i j
  | _,_=>0

def metricD (K:Matrix S S ℝ) (i j k:I):ℝ:=
  match i,j,k with
  | .inl _,.inr j,.inr k=>2*K j k
  | _,_,_=>0

def rawGamma (P W h:ℝ) (K:Matrix S S ℝ) (k i j:I):ℝ:=
  ∑ l:I,inverse5 P W h k l/2*
    (metricD K i l j+metricD K j l i-metricD K l i j)

def conn {n:Type*} (K M:Matrix n n ℝ) (k i j:Unit⊕n):ℝ:=
  match k,i,j with
  | .inl _,.inr i,.inr j=> -K i j
  | .inr k,.inl _,.inr j=> M k j
  | .inr k,.inr i,.inl _=> M k i
  | _,_,_=>0

theorem actual_connection (P W h:ℝ) (K:Matrix S S ℝ) (k i j:I) :
    rawGamma P W h K k i j = conn K (qi P W h*K) k i j := by
  cases k <;>cases i <;>cases j <;>
    simp [rawGamma,conn,metricD,inverse5,Fintype.sum_sum_type,Matrix.mul_apply] <;>
    ring

theorem original_metricD {r P W h A V d:ℝ} {p w g:ℝ→ℝ}
    (p0:p r=P) (w0:w r=W) (h0:g r=h)
    (dp:HasDerivAt p (2*A*P) r) (dw:HasDerivAt w (2*V*W) r)
    (dh:HasDerivAt g d r) (i j:I) :
    HasDerivAt (fun t=>metric5 (p t) (w t) (g t) i j)
      (metricD (K P W h A V d) (.inl ()) i j) r := by
  cases i <;>cases j <;>simp [metric5,metricD] <;>
    first | exact hasDerivAt_const r _ | exact actual_metric_jet p0 w0 h0 dp dw dh _ _

/-- Literal derivative of the block connection, once actual K,M and
their first jets are provided. -/
theorem conn_jet {r:ℝ} {K M:ℝ→Matrix S S ℝ} {Kj Mj:Matrix S S ℝ}
    (dK:∀i j,HasDerivAt (fun t=>K t i j) (Kj i j) r)
    (dM:∀i j,HasDerivAt (fun t=>M t i j) (Mj i j) r) (k i j:I) :
    HasDerivAt (fun t=>conn (K t) (M t) k i j) (conn Kj Mj k i j) r := by
  cases k <;>cases i <;>cases j <;>simp [conn] <;>
    first | exact hasDerivAt_const r _ | exact (dK _ _).neg | exact dM _ _

def dconn {n:Type*} (Kj Mj:Matrix n n ℝ) (a k i j:Unit⊕n):ℝ:=
  match a with | .inl _=>conn Kj Mj k i j | .inr _=>0

def rawRic {n:Type*} [Fintype n] (K M Kj Mj:Matrix n n ℝ) (i j:Unit⊕n):ℝ :=
  ∑ k:Unit⊕n,(dconn Kj Mj k k i j-dconn Kj Mj j k i k+
    ∑ l:Unit⊕n,(conn K M k k l*conn K M l i j-conn K M k j l*conn K M l i k))

theorem radial_row {n:Type*} [Fintype n] (K M Kj Mj:Matrix n n ℝ) :
    rawRic K M Kj Mj (.inl ()) (.inl ())= -Matrix.trace Mj-Matrix.trace (M*M) := by
  simp [rawRic,dconn,conn,Fintype.sum_sum_type,Matrix.trace,Matrix.mul_apply,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  try rw [Finset.sum_comm]
  ring

theorem mixed_row {n:Type*} [Fintype n] (K M Kj Mj:Matrix n n ℝ) (i:n) :
    rawRic K M Kj Mj (.inl ()) (.inr i)=0 ∧ rawRic K M Kj Mj (.inr i) (.inl ())=0 := by
  simp [rawRic,dconn,conn,Fintype.sum_sum_type]

theorem slice_row {n:Type*} [Fintype n] (K M Kj Mj:Matrix n n ℝ) (i j:n) :
    rawRic K M Kj Mj (.inr i) (.inr j)=
      -Kj i j-Matrix.trace M*K i j+(K*M) i j+(K*M) j i := by
  simp [rawRic,dconn,conn,Fintype.sum_sum_type, Matrix.trace,Matrix.mul_apply,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    ←Finset.sum_mul]
  rw [show (∑ x:n,M x j*K i x)=(∑ x:n,K i x*M x j) by
    apply Finset.sum_congr rfl;intro x hx;ring]
  ring

#print axioms original_metricD
#print axioms actual_connection
#print axioms conn_jet
#print axioms radial_row
#print axioms slice_row
end AdS5CFT4.Gauge.MagneticNull
