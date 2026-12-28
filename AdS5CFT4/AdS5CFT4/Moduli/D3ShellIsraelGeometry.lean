import AdS5CFT4.Moduli.D3DilatonWave
/-! Timelike radial shell in the original D3 metric. The normal is
oriented toward increasing r on BOTH sides, and the mixed extrinsic
curvature is defined using the actual radial derivatives of each
induced Gram row. A jump can be computed without multiplying
distributional curvature tensors. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Israel
open Real Matrix
open AdS5CFT4.Moduli.Absorb
open scoped Matrix BigOperators

abbrev Ix:=Fin 4⊕Fin 5
abbrev Mat:=Matrix Ix Ix ℝ

def index:Ix→Fin 10:=Sum.elim (fun i=>⟨i.val,by omega⟩) (fun j=>⟨5+j.val,by omega⟩)
theorem index_inj:Function.Injective index:=by
  intro a b h
  have K:=congrArg (fun i:Fin 10=>i.val) h
  cases a with
  | inl a=>
    cases b with
    | inl b=>
      change a.val=b.val at K
      exact congrArg Sum.inl (Fin.ext K)
    | inr b=>
      change a.val=5+b.val at K
      omega
  | inr a=>
    cases b with
    | inl b=>
      change 5+a.val=b.val at K
      omega
    | inr b=>
      change 5+a.val=5+b.val at K
      exact congrArg Sum.inr (Fin.ext (by omega))

def induced(H r:ℝ):Mat:=(radialMetric H r).submatrix index index
def sign(i:Fin 4):ℝ:=if i=0 then -1 else 1
def parallel(H:ℝ):ℝ:=(sqrt H)⁻¹
def sphere(H r:ℝ):ℝ:=sqrt H*r^2
def normal(H:ℝ):ℝ:=(sqrt (sqrt H))⁻¹
def rows(H r:ℝ)(i:Ix):ℝ:=Sum.elim (fun j=>sign j*parallel H) (fun _=>sphere H r) i

theorem actual_rows(H r:ℝ):induced H r=diagonal (rows H r):=by
  ext i j
  by_cases h:i=j
  · subst j
    cases i with
    | inl i=>fin_cases i <;>simp [induced,radialMetric,diagEntry,index,rows,sign,parallel]
    | inr j=>fin_cases j <;>simp [induced,radialMetric,diagEntry,index,rows,sphere]
  · simp [induced,radialMetric,Matrix.diagonal_apply,index_inj.ne h,h]

theorem unit_normal {H r:ℝ}(hp:0<H):
    normal H^2*diagEntry H r 4=1:=by
  have s:0<sqrt H:=sqrt_pos.mpr hp
  unfold normal
  norm_num [diagEntry]
  exact inv_mul_cancel₀ s.ne'

/-- Mixed curvature K^i_i=g^{ii} n^r∂_r g_{ii}/2; diagonal in the
actual induced shell frame, zero off-diagonal. -/
def mixedK(H:ℝ→ℝ)(r:ℝ):Mat:=diagonal (fun i=>
  normal (H r)/2 * deriv (fun x=>induced (H x) x i i) r/(induced (H r) r i i))

def kParallel(H d:ℝ):ℝ:= -normal H*d/(4*H)
def kSphere(H r d:ℝ):ℝ:=normal H*(1/r+d/(4*H))
def kRows(H r d:ℝ)(i:Ix):ℝ:=Sum.elim (fun _=>kParallel H d) (fun _=>kSphere H r d) i

theorem parallel_jet {H:ℝ→ℝ}{r d:ℝ}(hp:0<H r)(h:HasDerivAt H d r):
    HasDerivAt (fun x=>parallel (H x)) (-(d/(2*sqrt (H r)))/(sqrt (H r))^2) r:=by
  exact (h.sqrt hp.ne').inv (sqrt_pos.mpr hp).ne'

theorem sphere_jet {H:ℝ→ℝ}{r d:ℝ}(hp:0<H r)(h:HasDerivAt H d r):
    HasDerivAt (fun x=>sphere (H x) x) ((d/(2*sqrt (H r)))*r^2+sqrt (H r)*(2*r)) r:=by
  simpa [sphere,Pi.mul_apply,Pi.pow_apply] using (h.sqrt hp.ne').fun_mul ((hasDerivAt_id' r).fun_pow 2)

theorem actual_mixedK {H:ℝ→ℝ}{r d:ℝ}(hp:0<H r)(rp:0<r)(h:HasDerivAt H d r):
    mixedK H r=diagonal (kRows (H r) r d):=by
  have s:0<sqrt (H r):=sqrt_pos.mpr hp
  have ss:0<sqrt (sqrt (H r)):=sqrt_pos.mpr s
  simp_rw [mixedK,actual_rows,Matrix.diagonal_apply_eq]
  congr 1
  funext i
  cases i with
  | inl i=>
    have hs:sign i≠0:=by unfold sign;split <;>norm_num
    change normal (H r)/2*deriv (fun x=>sign i*parallel (H x)) r/(sign i*parallel (H r))=_
    rw [((parallel_jet hp h).const_mul (sign i)).deriv]
    unfold kRows kParallel parallel
    simp only [Sum.elim_inl]
    field_simp [hs,s.ne',hp.ne']
    rw [sq_sqrt hp.le]
    ring
  | inr i=>
    change normal (H r)/2*deriv (fun x=>sphere (H x) x) r/sphere (H r) r=_
    rw [(sphere_jet hp h).deriv]
    unfold kRows kSphere sphere
    simp only [Sum.elim_inr]
    field_simp [s.ne',hp.ne',rp.ne']
    rw [sq_sqrt hp.le]
    ring

theorem actual_trace(H r d:ℝ):
    Matrix.trace (diagonal (kRows H r d))=4*kParallel H d+5*kSphere H r d:=by
  simp [Matrix.trace,Fintype.sum_sum_type,kRows]

#print axioms actual_rows
#print axioms unit_normal
#print axioms actual_mixedK
#print axioms actual_trace
end AdS5CFT4.Moduli.UniformShell.Israel
