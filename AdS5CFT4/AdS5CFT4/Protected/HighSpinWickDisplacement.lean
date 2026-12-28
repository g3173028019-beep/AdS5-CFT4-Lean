import AdS5CFT4.Protected.HighSpinActualJets
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Actual real displacement chain rule. The source insertion changes
the sign of all of its coordinate derivatives, including complex
polarized combinations. This is valid for arbitrary smooth fields. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin
open AdS5CFT4.Gauge Finset
open scoped BigOperators ContDiff

def shiftArg (x:Point) (s:ℝ) (y:Point):Point:=x+s • y
lemma shiftArg_smooth(x:Point)(s:ℝ):ContDiff ℝ ∞ (shiftArg x s):=by
  have H:ContDiff ℝ ∞ (fun y:Point=>s • y):=(s • ContinuousLinearMap.id ℝ Point).contDiff
  exact ContDiff.add (f:=fun _:Point=>x) (g:=fun y:Point=>s • y) contDiff_const H
def translate(x:Point)(s:ℝ)(f:F):F:=⟨fun y=>f.val (shiftArg x s y),(show ContDiff ℝ ∞ f.val from f.property).comp (shiftArg_smooth x s)⟩
lemma d_translate(a:D)(x:Point)(s:ℝ)(f:F):d a (translate x s f)=(s:ℂ) • translate x s (d a f):=by
  ext y
  have A:HasFDerivAt (shiftArg x s) (s • ContinuousLinearMap.id ℝ Point) y:=by
    have H:HasFDerivAt (fun y:Point=>x+s • y) (0+s • ContinuousLinearMap.id ℝ Point) y:=(hasFDerivAt_const x y).add ((hasFDerivAt_id y).const_smul s)
    simpa [shiftArg] using H
  have B:HasFDerivAt (fun y=>f.val (shiftArg x s y))
      ((fderiv ℝ f.val (shiftArg x s y)).comp (s • ContinuousLinearMap.id ℝ Point)) y:=
    (((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp) _).hasFDerivAt).comp y A
  change fderiv ℝ (fun y=>f.val (shiftArg x s y)) y (direction a)=
      (s:ℂ)*(fderiv ℝ f.val (shiftArg x s y) (direction a))
  rw [B.fderiv]
  simp
lemma translate_add(x:Point)(s:ℝ)(f g:F):translate x s (f+g)=translate x s f+translate x s g:=rfl
lemma translate_smul(x:Point)(s:ℝ)(c:ℂ)(f:F):translate x s (c • f)=c • translate x s f:=rfl
def translateLin(x:Point)(s:ℝ):F→ₗ[ℂ]F where
  toFun:=translate x s
  map_add':=translate_add x s
  map_smul':=translate_smul x s
lemma translate_sum(x:Point)(s:ℝ)(T:Finset D)(f:D→F):translate x s (∑a∈T,f a)=∑a∈T,translate x s (f a):=map_sum (translateLin x s) f T
lemma along_translate(z:D→ℂ)(x:Point)(s:ℝ)(f:F):along z (translate x s f)=(s:ℂ) • translate x s (along z f):=by
  rw [along_apply,along_apply,translate_sum,smul_sum]
  apply sum_congr rfl;intro a ha
  rw [d_translate,translate_smul,smul_comm]
lemma jet_translate(z:D→ℂ)(x:Point)(s:ℝ)(k:ℕ)(f:F):
    jet z k (translate x s f)=(s:ℂ)^k • translate x s (jet z k f):=by
  induction k with
  |zero=>simp [jet_zero]
  |succ k ih=>
    rw [jet_succ,ih,map_smul,along_translate,smul_smul,←jet_succ,pow_succ]
/-- Δx=x−y and the derivative with respect to the second insertion:
negative sign for every derivative. This is the actual chain rule for
the separated propagator, not a Wick coefficient convention. -/
theorem actual_second_insertion(z:D→ℂ)(x:Point)(k:ℕ)(f:F)(y:Point):
    evaluate y (jet z k (translate x (-1) f))=
      (-1:ℂ)^k*evaluate (x-y) (jet z k f):=by
  rw [jet_translate,map_smul]
  simp only [Complex.ofReal_neg,Complex.ofReal_one,smul_eq_mul,eval_apply]
  congr 1
  change (jet z k f).val (shiftArg x (-1) y)=(jet z k f).val (x-y)
  congr 1
  simp [shiftArg,sub_eq_add_neg]
#print axioms actual_second_insertion
end AdS5CFT4.Protected.HighSpin
