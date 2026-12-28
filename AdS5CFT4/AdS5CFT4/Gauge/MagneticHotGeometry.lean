import AdS5CFT4.Gauge.MagneticWallEquations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-! # Original proper-radial Einstein–Maxwell equations for nonextremal magnetic branes
The lapse n, longitudinal length z and transverse length w are independent:
ds²=dr²−n²dt²+z²dz²+w²(dx²+dy²), F=B dx∧dy, L=1.
No existence hypothesis is hidden in a data constructor. All later theorems
taking OnShell are statements about arbitrary such exterior solutions. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticHot
open MagneticWall Real Set
open scoped Matrix ContDiff
structure Warp where
  n:ℝ→ℝ
  z:ℝ→ℝ
  w:ℝ→ℝ
def factors (m:Warp) (r:ℝ):Ax→ℝ:= ![-(m.n r)^2,(m.z r)^2,(m.w r)^2,(m.w r)^2]
def lnD (f:ℝ→ℝ) (r:ℝ):=deriv f r/f r
def slopes (m:Warp) (r:ℝ):Ax→ℝ:= ![lnD m.n r,lnD m.z r,lnD m.w r,lnD m.w r]
def acceleration (m:Warp) (r:ℝ) (i:Ax):=deriv (fun t=>slopes m t i) r
def mag2 (z:Ax→ℝ) (B:ℝ):=∑i:Dir,∑j:Dir,(xy B i j)^2/(diag z i*diag z j)
def stress (z:Ax→ℝ) (B:ℝ) (a b:Dir):=
  ((∑k:Dir,xy B a k*xy B b k/diag z k)-grid z a b*mag2 z B/6)/2
def eqns (m:Warp) (B r:ℝ):Prop:=∀a b:Dir,
  ric (factors m r) (slopes m r) (acceleration m r) a b+4*grid (factors m r) a b=stress (factors m r) B a b
structure OnShell (m:Warp) (B:ℝ):Prop where
  positive:∀r:ℝ,0<r→0<m.n r ∧ 0<m.z r ∧ 0<m.w r
  jets:∀r:ℝ,0<r→ContDiffAt ℝ 2 m.n r ∧ ContDiffAt ℝ 2 m.z r ∧ ContDiffAt ℝ 2 m.w r
  Einstein:∀r:ℝ,0<r→eqns m B r

lemma jet {f:ℝ→ℝ} {x:ℝ} (pos:0<f x) (reg:ContDiffAt ℝ 2 f x):HasDerivAt f (f x*lnD f x) x:=by
  apply (reg.differentiableAt (by decide)).hasDerivAt.congr_deriv;unfold lnD;field_simp [pos.ne']
lemma dj {f:ℝ→ℝ} {x:ℝ} (pos:0<f x) (reg:ContDiffAt ℝ 2 f x):DifferentiableAt ℝ (lnD f) x:=by
  have R:ContDiffAt ℝ 1 (deriv f) x:=(reg.fderiv_right (by decide)).clm_apply (g:=fun _ => (1:ℝ)) contDiffAt_const
  exact (R.differentiableAt (by decide)).div (reg.differentiableAt (by decide)) pos.ne'
theorem actual_geometry {m:Warp} {B r:ℝ} (h:OnShell m B) (p:0<r):
    (∀i:Ax,HasDerivAt (fun t=>factors m t i) (2*factors m r i*slopes m r i) r) ∧
    (∀i:Ax,HasDerivAt (fun t=>slopes m t i) (acceleration m r i) r):=by
  obtain ⟨n,z,w⟩:=h.positive r p;obtain ⟨N,Z,W⟩:=h.jets r p;constructor
  · intro i;fin_cases i
    · exact ((jet n N |>.pow 2).neg).congr_deriv (by simp [factors,slopes];ring)
    · exact ((jet z Z).pow 2).congr_deriv (by simp [factors,slopes];ring)
    · exact ((jet w W).pow 2).congr_deriv (by simp [factors,slopes];ring)
    · exact ((jet w W).pow 2).congr_deriv (by simp [factors,slopes];ring)
  · intro i;fin_cases i
    · exact (dj n N).hasDerivAt
    · exact (dj z Z).hasDerivAt
    · exact (dj w W).hasDerivAt
    · exact (dj w W).hasDerivAt

theorem christoffel_derivative {m:Warp} {B r:ℝ} (h:OnShell m B) (p:0<r) (k a b:Dir):
    HasDerivAt (fun t=>ch (factors m t) (slopes m t) k a b) (ch1 (factors m r) (slopes m r) (acceleration m r) k a b) r:=
  actual_connection_jet _ (actual_geometry h p).1 (actual_geometry h p).2 k a b

def properMass (m:Warp) (B r:ℝ):=(B/(m.w r)^2)^2
theorem maxwell_magnitude (m:Warp) (B r:ℝ):mag2 (factors m r) B=2*properMass m B r:=by
  norm_num [mag2,xy,diag,factors,Fintype.sum_option,Fin.sum_univ_four,properMass,div_pow,pow_two] <;>ring
theorem stress_mixed {m:Warp} {B r:ℝ} (p:0<m.w r) (a b:Dir):stress (factors m r) B a b=
    (if isPlane a then properMass m B r/3 else -properMass m B r/6)*grid (factors m r) a b:=by
  unfold stress;rw [maxwell_magnitude]
  rcases a with _|i <;>rcases b with _|j
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals norm_num [Fintype.sum_option,Fin.sum_univ_four,grid,diag,xy,isPlane,factors,properMass] <;>field_simp [p.ne'] <;>ring
def theta (m:Warp) (s:ℝ):=lnD m.n s+lnD m.z s+2*lnD m.w s
theorem shear_rows {m:Warp} {B r:ℝ} (h:OnShell m B) (p:0<r):
    deriv (lnD m.n) r-deriv (lnD m.z) r= -theta m r*(lnD m.n r-lnD m.z r) ∧
    deriv (lnD m.z) r-deriv (lnD m.w) r=properMass m B r/2-theta m r*(lnD m.z r-lnD m.w r):=by
  obtain ⟨n,z,w⟩:=h.positive r p
  have E (i:Ax):acceleration m r i+theta m r*slopes m r i=
      4-(if isPlane (some i) then properMass m B r/3 else -properMass m B r/6):=by
    have H:=h.Einstein r p (some i) (some i)
    have T:(∑a:Ax,slopes m r a)=theta m r:=by simp [slopes,theta,Fin.sum_univ_four];ring
    rw [ricci_ff,T,stress_mixed w] at H;simp only [ite_true,grid,diag] at H
    have NZ:factors m r i≠0:=by fin_cases i <;>simp [factors,n.ne',z.ne',w.ne']
    apply mul_right_cancel₀ (b:=factors m r i) NZ
    linear_combination -H
  have A:=E 0;have X:=E 1;have U:=E 2
  norm_num [isPlane,acceleration,slopes] at A X U
  constructor <;>linarith
#print axioms christoffel_derivative
#print axioms shear_rows
end AdS5CFT4.Gauge.MagneticHot
