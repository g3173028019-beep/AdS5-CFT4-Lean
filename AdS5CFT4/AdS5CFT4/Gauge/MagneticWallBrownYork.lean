import AdS5CFT4.Gauge.MagneticWallOriginal
import AdS5CFT4.Gauge.MagneticWallUVLog
/-! # Brown–York and boundary Maxwell counterterm on the same magnetic wall
Induced tangential slices are intrinsically flat. Convention with outward
proper normal is (K−3)h_ij−K_ij, in units L=1. For a diagonal mixed stress
the conformal boundary weight is e^{4ρ}. Maxwell local terms are evaluated
by varying the actual induced source functional, not by assuming an
anisotropy ratio. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Matrix
open scoped BigOperators Matrix
def metric4 (B t:ℝ):Matrix Ax Ax ℝ:=diagonal (zz B t)
def inv4 (B t:ℝ):Matrix Ax Ax ℝ:=diagonal (fun i=>(zz B t i)⁻¹)
def second (B t:ℝ):Matrix Ax Ax ℝ:=fun i j=>deriv (fun r=>grid (zz B r) (some i) (some j)) t/2
def mixedK (B t:ℝ):=inv4 B t * second B t
def byBare (B t:ℝ):=(((mixedK B t).trace-3)•(1:Matrix Ax Ax ℝ))-(mixedK B t)
theorem invert {B:ℝ} (b:B≠0) (t:ℝ):inv4 B t*metric4 B t=1:=by
  rw [inv4,metric4,Matrix.diagonal_mul_diagonal];ext i j
  by_cases ij:i=j
  · subst j;fin_cases i <;>simp [zz,Z,(W_pos b t).ne',show P t≠0 from (exp_pos _).ne']
  · simp [diagonal_apply,one_apply,ij]
theorem extrinsic {B:ℝ} (b:B≠0) (t:ℝ):mixedK B t=diagonal (uu t):=by
  ext i j;unfold mixedK inv4
  rw [diagonal_mul];unfold second
  rw [(metric_derivative b t _ _).deriv];by_cases e:i=j
  · subst j;simp [dgrid];have nz:zz B t i≠0:=by fin_cases i <;>simp [zz,Z,(W_pos b t).ne',show P t≠0 from (exp_pos _).ne']
    field_simp [nz] <;>ring
  · simp [e,Ne.symm e,dgrid,diagonal_apply]
theorem bare {B:ℝ} (b:B≠0) (t:ℝ):byBare B t=diagonal (slope (A0 t+2*V0 t-3) (2*A0 t+V0 t-3)):=by
  unfold byBare;rw [extrinsic b,Matrix.trace_diagonal];ext i j
  by_cases e:i=j
  · subst j;fin_cases i <;>simp [uu,slope,Fin.sum_univ_four] <;>ring
  · simp [e,diagonal_apply,one_apply]
def planes (i:Ax):Prop:=i=2 ∨ i=3
instance (i:Ax):Decidable (planes i):=inferInstanceAs (Decidable (_ ∨ _))
/-- Vary one diagonal metric component by exp(s), keeping the lower, fixed
source F_xy=B. sqrt|h| acquires exp(s/2). The two inverse-metric factors
raising F are retained and varied independently. -/
def sourceDensity (B t s:ℝ) (i:Ax):=
  exp (s/2)*density B t*(∑a:Ax,∑b:Ax,(xy B (some a) (some b))^2/
    ((if i=a then exp s*zz B t a else zz B t a)*(if i=b then exp s*zz B t b else zz B t b)))
def maxwellT (B t:ℝ) (i:Ax):= -deriv (fun s=>sourceDensity B t s i) 0/(2*density B t)
theorem source_shape {B:ℝ} (b:B≠0) (t s:ℝ) (i:Ax):
    sourceDensity B t s i=2*density B t*M0 t*exp ((if planes i then -s else s)/2):=by
  have e:exp (-s/2)*exp s=exp (s/2):=by rw [←exp_add];congr 1;ring
  rw [←flux b t]
  fin_cases i <;>norm_num [sourceDensity,Fin.sum_univ_four,xy,planes,zz,Z] <;>
    field_simp [(W_pos b t).ne',(exp_pos _).ne'] <;> ring_nf <;>ring_nf at e <;>rw [←e] <;>ring
theorem local_maxwell {B:ℝ} (b:B≠0) (t:ℝ) (i:Ax):
    maxwellT B t i=if planes i then M0 t/2 else -M0 t/2:=by
  have D:= (determinant_density b t).2
  unfold maxwellT;simp_rw [source_shape b]
  by_cases p:planes i
  · simp only [if_pos p];have d:=((((hasDerivAt_id' (0:ℝ)).neg.div_const 2).exp).const_mul (2*density B t*M0 t)).deriv
    try simp only [Pi.neg_apply] at d
    rw [d];norm_num;field_simp [D.ne'] <;>ring
  · simp only [if_neg p];have d:=((((hasDerivAt_id' (0:ℝ)).div_const 2).exp).const_mul (2*density B t*M0 t)).deriv
    try simp only [Pi.neg_apply] at d
    rw [d];norm_num;field_simp [D.ne'] <;>ring
def cutoff (B G ell κ t:ℝ):Matrix Ax Ax ℝ:=
  (exp (4*t)/(8*π*G)) • (byBare B t+diagonal (fun i=>(ell*t+κ)*maxwellT B t i))
theorem trace_cutoff {B:ℝ} (b:B≠0) (G ell κ t:ℝ):
    (cutoff B G ell κ t).trace=(exp (4*t)/(8*π*G))*6*(A0 t+V0 t-2):=by
  unfold cutoff;rw [bare b,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_diagonal,Matrix.trace_diagonal]
  simp_rw [local_maxwell b];simp [slope,planes,Fin.sum_univ_four];ring
#print axioms extrinsic
#print axioms local_maxwell
#print axioms trace_cutoff
end AdS5CFT4.Gauge.MagneticWall.Flow
