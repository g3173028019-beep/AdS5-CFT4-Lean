import AdS5CFT4.Protected.BKSLongRankThreeState
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4)
open scoped Classical BigOperators
def ncHt(t:ℝ)(F:Poly 2 3):Poly 2 3:=D2 0 1 F+C (t:ℂ)*D4 F
def ncHa(t:ℝ):ℝ:=36-528*t
def ncHb(t:ℝ):ℝ:= -30+840*t
def ncHc(t:ℝ):ℝ:= -8+152*t
def ncHd(t:ℝ):ℝ:=40-460*t
def ncDisc(t:ℝ):ℝ:=244-11144*t+128836*t^2
def ncLambdaP(t:ℝ):ℝ:=38-494*t+Real.sqrt (ncDisc t)
def ncLambdaM(t:ℝ):ℝ:=38-494*t-Real.sqrt (ncDisc t)
lemma ncDisc_pos(t:ℝ):0<ncDisc t:=by unfold ncDisc;nlinarith [sq_nonneg (257672*t-11144)]
lemma ncLambda_sum(t:ℝ):ncLambdaP t+ncLambdaM t=ncHa t+ncHd t:=by unfold ncLambdaP ncLambdaM ncHa ncHd;ring
lemma ncLambda_gap(t:ℝ):ncLambdaM t<ncLambdaP t:=by unfold ncLambdaM ncLambdaP;linarith [Real.sqrt_pos.2 (ncDisc_pos t)]
lemma ncLambda_charP(t:ℝ):(ncHa t-ncLambdaP t)*(ncHd t-ncLambdaP t)-ncHb t*ncHc t=0:=by
 have H:=Real.sq_sqrt (ncDisc_pos t).le
 unfold ncHa ncHb ncHc ncHd ncLambdaP ncDisc at *
 nlinarith
lemma ncLambda_charM(t:ℝ):(ncHa t-ncLambdaM t)*(ncHd t-ncLambdaM t)-ncHb t*ncHc t=0:=by
 have H:=Real.sq_sqrt (ncDisc_pos t).le
 unfold ncHa ncHb ncHc ncHd ncLambdaM ncDisc at *
 nlinarith
theorem actual_ncHt_state(t:ℝ)(a b:ℂ):ncHt t (ncLongState a b)=ncLongState ((ncHa t:ℂ)*a+(ncHb t:ℂ)*b) ((ncHc t:ℂ)*a+(ncHd t:ℂ)*b):=by
 rw [ncHt,actual_ncLongState_D2,actual_ncLongState_D4,ncLongState_scale,ncLongState_add]
 unfold ncHa ncHb ncHc ncHd
 congr 1 <;>push_cast <;>ring
lemma ncEigen_from_coords(t lam x y:ℝ)(H:x≠0∨y≠0)(h1:ncHa t*x+ncHb t*y=lam*x)(h2:ncHc t*x+ncHd t*y=lam*y):∃F:Poly 2 3,F≠0∧ncHt t F=C (lam:ℂ)*F:=by
 have Hc:(x:ℂ)≠0∨(y:ℂ)≠0:=by rcases H with h|h;exact Or.inl (by exact_mod_cast h);exact Or.inr (by exact_mod_cast h)
 refine ⟨ncLongState (x:ℂ) (y:ℂ),actual_ncLongState_nonzero _ _ Hc,?_⟩
 rw [actual_ncHt_state,ncLongState_scale]
 have E1:(ncHa t:ℂ)*(x:ℂ)+(ncHb t:ℂ)*(y:ℂ)=(lam:ℂ)*(x:ℂ):=by exact_mod_cast h1
 have E2:(ncHc t:ℂ)*(x:ℂ)+(ncHd t:ℂ)*(y:ℂ)=(lam:ℂ)*(y:ℂ):=by exact_mod_cast h2
 rw [E1,E2]
theorem actual_ncLongEigen(t lam:ℝ)(H:(ncHa t-lam)*(ncHd t-lam)-ncHb t*ncHc t=0):∃F:Poly 2 3,F≠0∧ncHt t F=C (lam:ℂ)*F:=by
 by_cases b:ncHb t=0
 · have c:ncHc t≠0:=by intro e;unfold ncHb at b;unfold ncHc at e;linarith
   apply ncEigen_from_coords t lam (lam-ncHd t) (ncHc t) (Or.inr c)
   · linear_combination -H
   · ring
 · apply ncEigen_from_coords t lam (ncHb t) (lam-ncHa t) (Or.inl b)
   · ring
   · linear_combination -H
theorem actual_ncTwo_branches(t:ℝ):ncLambdaM t<ncLambdaP t ∧ (∃F:Poly 2 3,F≠0∧ncHt t F=C (ncLambdaM t:ℂ)*F) ∧ (∃F:Poly 2 3,F≠0∧ncHt t F=C (ncLambdaP t:ℂ)*F):=⟨ncLambda_gap t,actual_ncLongEigen t _ (ncLambda_charM t),actual_ncLongEigen t _ (ncLambda_charP t)⟩
#print axioms ncDisc_pos
#print axioms actual_ncHt_state
#print axioms actual_ncTwo_branches
end AdS5CFT4.Protected.TwoLoopBPS
