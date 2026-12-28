import AdS5CFT4.Perturbative.QSCKonishiRealTrial
import AdS5CFT4.Perturbative.QSCCutReflection
import AdS5CFT4.Perturbative.QSCKonishiCutNonzero

/-! Actual same-bank cut Q reflection of the real-slice
physical trial. It follows from the real source,
the actual upper mixed matrix at u+i/2, and the
literal bank root x(−t)=−conj x(t). -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.ShortCut (upperRoot)
open scoped ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false

theorem upperRoot_flip(g t:ℝ):upperRoot g (-t)=upperFlip (upperRoot g t):=by
  apply Complex.ext <;>simp [upperRoot,upperFlip,neg_div]
theorem actual_bank_flip(g t:ℝ)(b:Bool):bankRoot g b (-t)=upperFlip (bankRoot g b t):=by
  cases b <;>simp [bankRoot,upperRoot_flip,upperFlip_inv]

theorem trialBank_flip(g d:ℝ)(c:Fin 4→Polynomial ℂ)(s:Vec4)
    (S:PhysicalRealitySigns s)(R:LaurentReality s (trialLaurent g d c))(b:Bool)(t:ℝ):
    trialBankP g d c b (-t)=(fun a=>rowFlip s a*conj (trialBankP g d c b t a)):=by
  funext a
  change laurentAtRoot (trialLaurent g d c) (bankRoot g b (-t)) a=
    rowFlip s a*conj (laurentAtRoot (trialLaurent g d c) (bankRoot g b t) a)
  rw [actual_bank_flip,laurent_root_flip s _ S.1 R]

theorem downQ_reflect(s:Vec4)(d:ℝ)(Sign:RowSigns s)(r:Vec4)(Q:Mat4)(i:Fin 4):
    downQ (fun a=>rowFlip s a*conj (r a)) (matrixReflection s d Q) i=
      colFlip d i*conj (downQ r Q i):=by
  unfold downQ
  simp only [Pi.neg_apply,vecMul,dotProduct,map_neg,map_sum,map_mul, matrixReflection,
    mul_diagonal,diagonal_mul,conjMat]
  have J(a:Fin 4):
      rowFlip s a*conj (r a)*(rowFlip s a*conj (Q a i)*colFlip d i)=
        colFlip d i*(conj (r a)*conj (Q a i)):=by
    calc
      _=(rowFlip s a*rowFlip s a)*(colFlip d i*(conj (r a)*conj (Q a i))):=by ring
      _=_:=by rw [rowFlip_square s Sign,one_mul]
  simp_rw [J]
  rw [←Finset.mul_sum]
  ring

theorem physical_cut_reflect {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c)(s:Vec4)
    (S:PhysicalRealitySigns s)(R:LaurentReality s (trialLaurent g d c))
    (Q:∀z,0<z.im→T.mixed.Q (upperFlip z)=matrixReflection s d (T.mixed.Q z))
    (b:Bool)(t:ℝ)(i:Fin 4):
    trialCutQ T b (-t) i=colFlip d i*conj (trialCutQ T b t i):=by
  unfold trialCutQ cutQRaw
  rw [trialBank_flip g d c s S R b t,chi_conj_reality s S]
  have H:upperFlip ((t:ℂ)+I/2)=((-t:ℝ):ℂ)+I/2:=by
    rw [upperFlip_half];simp [upperFlip]
  rw [←H,Q _ (by norm_num [Complex.add_im])]
  exact downQ_reflect s d S.1 _ _ i

#print axioms trialBank_flip
#print axioms physical_cut_reflect
end AdS5CFT4.Perturbative.QSC.MixedQ
