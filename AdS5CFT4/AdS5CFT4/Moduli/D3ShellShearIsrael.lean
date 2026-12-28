import AdS5CFT4.Moduli.D3ShellDBIMatrixVariation
/-! Selected, static-radius shell with diagonalized trace-free
worldvolume shear in spatial directions 1 and 2. Exponential
deformation preserves the actual four-volume. At first order this
is the usual off-diagonal shear after a constant 45-degree rotation.
The shell position and internal Gram are fixed. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Israel
open Real Matrix Finset
open scoped Matrix BigOperators

def pol(i:Fin 4):ℝ:=if i=1 then 1 else if i=2 then -1 else 0
def polRow:Ix→ℝ:=Sum.elim pol (fun _=>0)
def shearInduced(H r ε f:ℝ):Mat:=
  diagonal (fun i=>rows H r i*exp (2*ε*polRow i*f))
def shearMixed(H f:ℝ→ℝ)(r ε:ℝ):Mat:=
  diagonal (fun i=>normal (H r)/2*
    deriv (fun x=>shearInduced (H x) x ε (f x) i i) r/
    shearInduced (H r) r ε (f r) i i)

theorem pol_trace:(∑i:Ix,polRow i)=0:=by norm_num [polRow,Fintype.sum_sum_type,Fin.sum_univ_four,pol]

theorem original_induced_zero(H r f:ℝ):shearInduced H r 0 f=induced H r:=by
  rw [actual_rows]
  simp [shearInduced]

theorem rows_nonzero {H r:ℝ}(hp:0<H)(rp:0<r)(i:Ix):rows H r i≠0:=by
  cases i with
  | inl i=>
    change sign i*(sqrt H)⁻¹≠0
    have s:sign i≠0:=by unfold sign;split_ifs <;>norm_num
    exact mul_ne_zero s (inv_ne_zero (sqrt_pos.mpr hp).ne')
  | inr i=>
    change sqrt H*r^2≠0
    positivity

theorem exact_shear_mixed {H f:ℝ→ℝ}{r df:ℝ}(hp:0<H r)(rp:0<r)(ε:ℝ)
    (h:HasDerivAt f df r)
    (hr:∀i,DifferentiableAt ℝ (fun x=>rows (H x) x i) r):
    shearMixed H f r ε=mixedK H r+((normal (H r))*ε*df) • diagonal polRow:=by
  rw [shearMixed,mixedK]
  ext i j
  by_cases e:i=j
  · subst j
    simp only [shearInduced,actual_rows,Matrix.diagonal_apply_eq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    have E:HasDerivAt (fun x=>exp (2*ε*polRow i*f x))
      (2*ε*polRow i*df*exp (2*ε*polRow i*f r)) r:=by
      apply ((h.const_mul (2*ε*polRow i)).exp).congr_deriv
      ring
    have J:HasDerivAt (fun x=>rows (H x) x i*exp (2*ε*polRow i*f x))
      (deriv (fun x=>rows (H x) x i) r*exp (2*ε*polRow i*f r)+
        rows (H r) r i*(2*ε*polRow i*df*exp (2*ε*polRow i*f r))) r:=
      (hr i).hasDerivAt.fun_mul E
    rw [J.deriv]
    field_simp [rows_nonzero hp rp i,(exp_pos _).ne'] <;>ring
  · simp [shearInduced,Matrix.diagonal_apply,e]

theorem background_rows_differentiable {H:ℝ→ℝ}{r d:ℝ}(hp:0<H r)(h:HasDerivAt H d r)(i:Ix):
    DifferentiableAt ℝ (fun x=>rows (H x) x i) r:=by
  cases i with
  | inl j=>exact ((parallel_jet hp h).const_mul (sign j)).differentiableAt
  | inr j=>exact (sphere_jet hp h).differentiableAt

theorem exact_shear_trace {H f:ℝ→ℝ}{r df:ℝ}(hp:0<H r)(rp:0<r)(ε:ℝ)
    (h:HasDerivAt f df r)
    (hr:∀i,DifferentiableAt ℝ (fun x=>rows (H x) x i) r):
    (shearMixed H f r ε).trace=(mixedK H r).trace:=by
  rw [exact_shear_mixed hp rp ε h hr,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_diagonal,pol_trace]
  simp

def shearJunction(h Q R:ℝ)(fo fi:ℝ→ℝ)(ε:ℝ):Mat:=
  let J:=shearMixed (outerH h Q) fo R ε-shearMixed (innerH h Q R) fi R ε
  J-Matrix.trace J • 1

theorem shear_jump {h Q R:ℝ}(hp:0<shellValue h Q R)(rp:0<R)
    (fo fi:ℝ→ℝ)(ε:ℝ){do_ di:ℝ}(ho:HasDerivAt fo do_ R)(hi:HasDerivAt fi di R):
    shearJunction h Q R fo fi ε=junction h Q R+
      (normal (shellValue h Q R)*ε*(do_-di)) • diagonal polRow:=by
  have O:=background_rows_differentiable (show 0<outerH h Q R from hp) (outer_jet h Q rp)
  have I:=background_rows_differentiable (show 0 < innerH h Q R R from hp) (inner_jet h Q R R)
  unfold shearJunction junction curvatureJump
  dsimp only
  rw [Matrix.trace_sub,exact_shear_trace (H:=outerH h Q) hp rp ε ho O,
    exact_shear_trace (H:=innerH h Q R) hp rp ε hi I,
    exact_shear_mixed (H:=outerH h Q) hp rp ε ho O,
    exact_shear_mixed (H:=innerH h Q R) hp rp ε hi I,Matrix.trace_sub]
  change mixedK _ _+ (normal (shellValue h Q R)*ε*do_) • diagonal polRow-
    (mixedK _ _+(normal (shellValue h Q R)*ε*di) • diagonal polRow)-_ =
    mixedK _ _-mixedK _ _-_+_
  module

theorem actual_shear_match_iff {h Q R:ℝ}(hp:0<shellValue h Q R)(rp:0<R)
    (fo fi:ℝ→ℝ){ε do_ di:ℝ}(en:ε≠0)(ho:HasDerivAt fo do_ R)(hi:HasDerivAt fi di R):
    shearJunction h Q R fo fi ε=junction h Q R↔do_=di:=by
  rw [shear_jump hp rp fo fi ε ho hi]
  constructor
  · intro E
    have z:=congrArg (fun M:Mat=>M (.inl 1) (.inl 1)) E
    simp [polRow,pol,Matrix.add_apply,Matrix.smul_apply] at z
    have n:normal (shellValue h Q R)≠0:=by unfold normal;positivity
    exact sub_eq_zero.mp (by apply (mul_left_cancel₀ (mul_ne_zero n en));simpa using z)
  · intro eq
    rw [eq,sub_self,mul_zero,zero_smul,add_zero]

#print axioms exact_shear_mixed
#print axioms exact_shear_trace
#print axioms actual_shear_match_iff
end AdS5CFT4.Moduli.UniformShell.Israel
