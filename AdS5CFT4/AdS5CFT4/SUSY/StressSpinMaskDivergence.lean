import AdS5CFT4.SUSY.StressFullSpinOscillator
/-! Actual mixed (1,1) stress conformal divergence, not a
character subtraction. The four Clebsch terms are the original
P and lowering operators on the genuine normalized packet.
Ordinary kernel certificate tests cancellation of the full
occupation coefficients after all these actual actions. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct

def fullPush(t:FullTerm):List FullTerm→List FullTerm
 | []=>if t.z=0 then [] else [t]
 | u::l=>if t.p=u.p then
    if t.z+u.z=0 then l else ⟨t.z+u.z,u.p⟩::l
   else u::fullPush t l
def fullCompress(l:List FullTerm):List FullTerm:=l.foldr fullPush []
lemma fullPush_sound(t:FullTerm)(l:List FullTerm):fullEval (fullPush t l)=fullVal t+fullEval l:=by
 induction l with
 | nil=>by_cases h:t.z=0 <;>simp [fullPush,h,fullVal,fullEval]
 | cons u l ih=>
    by_cases h:t.p=u.p
    · by_cases hz:t.z+u.z=0
      · rw [fullPush,if_pos h,if_pos hz,fullEval_cons,fullVal,fullVal,h,←add_assoc,←add_smul]
        have J:(t.z:ℂ)+(u.z:ℂ)=0:=by exact_mod_cast hz
        rw [J,zero_smul,zero_add]
      · rw [fullPush,if_pos h,if_neg hz,fullEval_cons,fullEval_cons,fullVal,fullVal,fullVal,h,Int.cast_add,add_smul]
        abel
    · simp [fullPush,h,fullEval_cons,ih]
      abel
theorem fullCompress_sound(l:List FullTerm):fullEval (fullCompress l)=fullEval l:=by
 induction l with
 | nil=>rfl
 | cons t l ih=>change fullEval (fullPush t (fullCompress l))=_
                rw [fullPush_sound,ih,fullEval_cons]
def fullScaleTerm(z:ℤ)(t:FullTerm):FullTerm:=⟨z*t.z,t.p⟩
lemma fullScale_sound(z:ℤ)(l:List FullTerm):fullEval (l.map (fullScaleTerm z))=(z:ℂ) • fullEval l:=by
 induction l with
 | nil=>simp [fullEval]
 | cons t l ih=>rw [List.map_cons,fullEval_cons,fullEval_cons,ih]
                simp [fullScaleTerm,fullVal,Int.cast_mul,smul_smul,smul_add]
def fullPK(i j:Fin 2)(l:List FullTerm):List FullTerm:=fullCompress (l.flatMap (fullPTerm i j))
def fullLK(a:Bool)(l:List FullTerm):List FullTerm:=fullCompress (l.flatMap (fullLTerm a))
lemma fullPK_sound(i j:Fin 2)(l:List FullTerm):fullEval (fullPK i j l)=doubleOp (P i j) (fullEval l):=by
 rw [fullPK,fullCompress_sound,full_PCompile]
lemma fullLK_sound(a:Bool)(l:List FullTerm):fullEval (fullLK a l)=doubleOp (spinLower a) (fullEval l):=by
 rw [fullLK,fullCompress_sound,full_LCompile]

def fullStressSeed:List FullTerm:=spinMaskClosed.map fullTermEmbed
lemma full_seed_actual:actualSpinTwo=fullEval fullStressSeed:=by
 rw [spin_closed_value,fullStressSeed,fullEval_embed]
def actualStressDivergence(w:DoubleFock):DoubleFock:=
 (4:ℂ) • doubleOp (P 1 1) w+(-2:ℂ) • doubleOp (P 0 1) (doubleOp (spinLower true) w)+
 (-2:ℂ) • doubleOp (P 1 0) (doubleOp (spinLower false) w)+
 doubleOp (P 0 0) (doubleOp (spinLower true) (doubleOp (spinLower false) w))
def fullDivRaw:List FullTerm:=
 (fullPK 1 1 fullStressSeed).map (fullScaleTerm 4)++
 (fullPK 0 1 (fullLK true fullStressSeed)).map (fullScaleTerm (-2))++
 (fullPK 1 0 (fullLK false fullStressSeed)).map (fullScaleTerm (-2))++
 fullPK 0 0 (fullLK true (fullLK false fullStressSeed))
def fullDivPacket:List FullTerm:=fullCompress fullDivRaw
theorem actual_divergence_read:actualStressDivergence actualSpinTwo=fullEval fullDivPacket:=by
 rw [actualStressDivergence,full_seed_actual,fullDivPacket,fullCompress_sound,fullDivRaw]
 simp only [fullEval_append,fullScale_sound,fullPK_sound,fullLK_sound]
 norm_num
set_option maxRecDepth 4096 in
lemma stress_divergence_coefficients:fullDivPacket=[]:=by decide +kernel
theorem actual_stress_conserved:actualStressDivergence actualSpinTwo=0:=by
 rw [actual_divergence_read,stress_divergence_coefficients]
 rfl
theorem lower_stress_divergence(a b:Bool):
 doubleOp (spinLower a) (doubleOp (spinLower b) (actualStressDivergence actualSpinTwo))=0:=by
 rw [actual_stress_conserved,map_zero,map_zero]
#print axioms actual_divergence_read
#print axioms stress_divergence_coefficients
#print axioms actual_stress_conserved
end AdS5CFT4.SUSY.Singleton.Stress
