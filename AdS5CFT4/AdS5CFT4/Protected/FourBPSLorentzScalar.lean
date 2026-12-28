import AdS5CFT4.Protected.FourBPSSpinBracket
/-! The actual four-charge word is a Lorentz scalar, not
merely a state of zero spin Cartan weight. Its both SU(2)
raising/lowering generators vanish by the exterior square
of each true Q component. The two diagonal occupation
eigenvalues are equal, so the traceless diagonal vanishes. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
open scoped TensorProduct

lemma spin_seed_one(ch:Bool)(i j:Fin 2):spinOp ch i j (basis zOcc)=0:=by
 unfold spinOp zOcc
 simp [Module.End.mul_apply,annih_basis]
lemma spin_seed(ch:Bool)(i j:Fin 2):Wspin ch i j fourPrimary=0:=by
 unfold Wspin wordEven fourPrimary
 simp only [LinearMap.sum_apply]
 apply sum_eq_zero;intro k _
 rw [wordBasis_read]
 unfold site
 rw [PiTensorProduct.map_tprod]
 apply (PiTensorProduct.tprod ℂ).map_coord_zero k
 simp [siteFamily_here,p0,spin_seed_one]

lemma q_twice(ch:Bool)(s:Fin 2)(v:WordFock 4):Wq ch s (Wq ch s v)=0:=by
 have E:=congrArg (fun A:WOp 4=>A v) (actual_word_Qsquare ch s)
 exact E

lemma spin_on_q(ch d:Bool)(i j s:Fin 2)(v:WordFock 4):
 Wspin ch i j (Wq d s v)=Wq d s (Wspin ch i j v)+
   (if ch=d∧j=s then Wq ch i v else 0):=by
 have E:=congrArg (fun A:WOp 4=>A v) (actual_spin_word_bracket ch d i j s)
 change Wspin ch i j (Wq d s v)-Wq d s (Wspin ch i j v)=_ at E
 by_cases H:ch=d∧j=s
 · rw [if_pos H] at E ⊢
   exact sub_eq_iff_eq_add'.mp E
 · rw [if_neg H] at E ⊢
   simp only [LinearMap.zero_apply] at E
   rw [add_zero]
   exact sub_eq_zero.mp E

theorem actual_lorentz_generators(ch:Bool)(i j:Fin 2):
 Wspin ch i j d4=if i=j then d4 else 0:=by
 change Wspin ch i j (Wq false 1 (Wq false 0 (Wq true 1 (Wq true 0 fourPrimary))))=
  if i=j then Wq false 1 (Wq false 0 (Wq true 1 (Wq true 0 fourPrimary))) else 0
 cases ch <;>fin_cases i <;>fin_cases j <;>
 simp [spin_on_q,spin_seed,q_twice]

theorem actual_lorentz_scalar(ch:Bool):
 Wspin ch 0 1 d4=0∧Wspin ch 1 0 d4=0∧Wspin ch 0 0 d4-Wspin ch 1 1 d4=0:=by
 simp [actual_lorentz_generators]

#print axioms actual_lorentz_generators
#print axioms actual_lorentz_scalar
end AdS5CFT4.Protected.FourBPS
