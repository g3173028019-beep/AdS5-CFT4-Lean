import AdS5CFT4.Gauge.STULongWarpFrame
/-! Literal warp first/second event jets, with arbitrary symmetric
base Hessian. The true derivative of the warp connection includes
the derivative of the e^(6B) internal-external mixing term. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators
abbrev V2:=N→N→ℝ
def liftH(H:V2)(a i:X):ℝ:=if ha:a.val<3 then if hi:i.val<3 then H ⟨a.val,ha⟩ ⟨i.val,hi⟩ else 0 else 0
def gammaD(B:ℝ)(b:V)(H:V2)(a i j k:X):ℝ:=
  if i.val<3 then
    if j.val<3 then
      if k.val<3 then -2*(δ i j*liftH H a k+δ i k*liftH H a j-δ j k*η i*η j*liftH H a i) else 0
    else if k.val<3 then 0 else -exp (6*B)*δ j k*η i*(liftH H a i+6*grad b a*grad b i)
  else
    if j.val<3 then if k.val<3 then 0 else δ i k*liftH H a j
    else if k.val<3 then δ i j*liftH H a k else 0
theorem grad_jet{H:V2}{x:ℝ}{bf:ℝ→V}(a i:X)
    (J:∀j:N,HasDerivAt (fun t=>bf t j) (liftH H a (ext j)) x):
    HasDerivAt (fun t=>grad (bf t) i) (liftH H a i) x:=by
  by_cases hi:i.val<3
  · let j:N:=⟨i.val,hi⟩
    have E:ext j=i:=Fin.ext rfl
    simpa only [grad,dif_pos hi,E] using J j
  · have L:liftH H a i=0:=by unfold liftH;split <;>simp [hi]
    simp only [grad,dif_neg hi,L]
    exact hasDerivAt_const _ _
theorem gamma_actual_jet{B:ℝ}{b:V}{H:V2}{x:ℝ}{Bf:ℝ→ℝ}{bf:ℝ→V}(a i j k:X)
    (J:HasDerivAt Bf (grad b a) x)(B0:Bf x=B)
    (K:∀j:N,HasDerivAt (fun t=>bf t j) (liftH H a (ext j)) x)(b0:bf x=b):
    HasDerivAt (fun t=>gamma (Bf t) (bf t) i j k) (gammaD B b H a i j k) x:=by
  have Ji:=grad_jet a i K
  have Jj:=grad_jet a j K
  have Jk:=grad_jet a k K
  unfold gamma gammaD
  by_cases hi:i.val<3
  · simp only [if_pos hi]
    by_cases hj:j.val<3
    · simp only [if_pos hj]
      by_cases hk:k.val<3
      · simp only [if_pos hk]
        exact ((((Jk.const_mul (δ i j)).add (Jj.const_mul (δ i k))).sub
          (Ji.const_mul (δ j k*η i*η j))).const_mul (-2))
      · simp only [if_neg hk];exact hasDerivAt_const _ _
    · simp only [if_neg hj]
      by_cases hk:k.val<3
      · simp only [if_pos hk];exact hasDerivAt_const _ _
      · simp only [if_neg hk]
        have E:=((((J.const_mul 6).exp).neg.mul_const (δ j k*η i)).mul Ji)
        convert E using 1
        · funext t;simp only [Pi.mul_apply,Pi.neg_apply];ring
        · simp only [Pi.neg_apply,B0,b0];ring
  · simp only [if_neg hi]
    by_cases hj:j.val<3
    · simp only [if_pos hj]
      by_cases hk:k.val<3
      · simp only [if_pos hk];exact hasDerivAt_const _ _
      · simp only [if_neg hk];exact Jj.const_mul _
    · simp only [if_neg hj]
      by_cases hk:k.val<3
      · simp only [if_pos hk];exact Jk.const_mul _
      · simp only [if_neg hk];exact hasDerivAt_const _ _
-- Any true normal-coordinate base curvature jet is separately retained.
-- At the event Γbase=0, the Ricci contribution from its derivative
-- lift is therefore linear, only present in external rows.
def baseLiftD (D:N→N→N→N→ℝ)(a i j k:X):ℝ:=
  if ha:a.val<3 then if hi:i.val<3 then if hj:j.val<3 then if hk:k.val<3 then
    D ⟨a.val,ha⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩ ⟨k.val,hk⟩ else 0 else 0 else 0 else 0
def baseRic(D:N→N→N→N→ℝ)(j k:N):ℝ:=∑i:N,(D i i j k-D k i j i)
def liftRic(D:N→N→N→N→ℝ)(j k:X):ℝ:=
  if hj:j.val<3 then if hk:k.val<3 then baseRic D ⟨j.val,hj⟩ ⟨k.val,hk⟩ else 0 else 0
theorem true_base_lift(D:N→N→N→N→ℝ)(j k:X):
    (∑i:X,(baseLiftD D i i j k-baseLiftD D k i j i))=liftRic D j k:=by
  fin_cases j <;>fin_cases k <;>norm_num [baseLiftD,liftRic,baseRic,Fin.sum_univ_succ]
#print axioms gamma_actual_jet
#print axioms true_base_lift
end AdS5CFT4.Gauge.STULong
