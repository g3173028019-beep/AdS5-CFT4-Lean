import AdS5CFT4.Protected.GiantFermionOriginalWave

/-! Actual field jets of the selected original 32-component spinor,
and the complete projected doubled equation. The field is the
complexification of the real MW doublet; its paired Majorana real
solutions follow from the real form of the same linear equation.
This is a selected classical spectrum, not a determinant/index. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFermion
open AdS5CFT4.SUSY.IIBSpin
open AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Protected.GiantFluct (timeWave E_scale)
open Matrix
open scoped Quaternion

lemma embed_coord(b:Bool)(i:S32):∃z:ℂ,∃a:Fin 2,∀w:W2,embed b w i=z*w a:=by
 rcases i with ⟨i,j⟩|j
 · rcases i with i|i
   · refine ⟨aSeed b j,i,fun w=>?_⟩
     simp [embed,left,tens,sEmbed,mul_comm]
   · refine ⟨(-sgn b*Complex.I)*aSeed b j,i,fun w=>?_⟩
     simp [embed,left,tens,sEmbed,mul_assoc,mul_left_comm,mul_comm]
 · exact ⟨0,0,by intro w;simp [embed,left]⟩

def physicalWave(b:Bool)(n:ℕ)(t:ℝ)(q:H):V32:=embed b (selectedWave b n t q)

lemma true_field_time(b:Bool)(n:ℕ)(t:ℝ)(q:H):
 (fun i=>deriv (fun x=>physicalWave b n x q i) t)=
 embed b (fun a=>deriv (fun x=>selectedWave b n x q a) t):=by
 ext i
 obtain ⟨z,a,H⟩:=embed_coord b i
 have G:(fun x=>physicalWave b n x q i)=fun x=>z*selectedWave b n x q a:=funext fun x=>H _
 rw [G,H,((measured_time b n t q a).const_mul z).deriv,(measured_time b n t q a).deriv]

lemma true_field_space(b:Bool)(n:ℕ)(t:ℝ)(q:H)(j:Fin 3):
 (fun i=>E j (fun x=>physicalWave b n t x i) q)=
 embed b (fun a=>E j (fun x=>selectedWave b n t x a) q):=by
 ext i
 obtain ⟨z,a,H⟩:=embed_coord b i
 have G:(fun x=>physicalWave b n t x i)=fun x=>z*selectedWave b n t x a:=funext fun x=>H _
 rw [G,H,E_scale]
 exact (seed_differentiable n a q).const_mul _

lemma original_first_zero_iff(Θ:V32×V32):
 (unprojected Θ).1=0 ↔ unprojected Θ=0:=by
 constructor
 · intro h
   apply Prod.ext
   · exact h
   · have H: (unprojected Θ).2= -vol4 *ᵥ (unprojected Θ).1:=by
      change Θ.2-vol4 *ᵥ Θ.1= (-vol4) *ᵥ (Θ.1-(-(vol4 *ᵥ Θ.2)))
      rw [sub_neg_eq_add,Matrix.neg_mulVec,Matrix.mulVec_add,max_vol_apply_twice,neg_add_rev,neg_neg,sub_eq_add_neg]
     rw [H,h,Matrix.mulVec_zero];rfl
 · intro h;exact congrArg Prod.fst h

lemma embed_zero(b:Bool):embed b (0:W2)=0:=by
 ext i;obtain ⟨z,a,H⟩:=embed_coord b i
 rw [H];simp

theorem actual_physical_wave(qnormal:Fin 4→ℝ)(b:Bool)(n:ℕ)(t:ℝ)(q:H):
 rawWorld qnormal t (physicalWave b n t q)
   (fun a=>deriv (fun x=>physicalWave b n x q a) t)
   (fun i a=>E i (fun x=>physicalWave b n t x a) q)=0:=by
 have S:(fun (i:Fin 3) a=>E i (fun x=>physicalWave b n t x a) q)=(fun i=>embed b (fun a=>E i (fun x=>selectedWave b n t x a) q)):=funext fun i=>true_field_space b n t q i
 rw [true_field_time,S]
 change rawWorld qnormal t (embed b _) (embed b _) (fun i=>embed b _)=0
 have H:=measured_Weyl_world qnormal t b (selectedWave b n t q)
   (fun a=>deriv (fun x=>selectedWave b n x q a) t)
   (fun i a=>E i (fun x=>selectedWave b n t x a) q)
 rw [measured_frequency] at H
 have Z:=embed_zero b
 rw [Z] at H
 have I0:Complex.I≠0:=Complex.I_ne_zero
 have J:= (smul_eq_zero.mp H).resolve_left I0
 have K:=congrArg (fun v:V32=>T *ᵥ v) J
 rw [Matrix.mulVec_mulVec,mul_neg,T_sq,neg_neg,Matrix.one_mulVec,Matrix.mulVec_zero] at K
 exact K

theorem selected_wave_nonzero(b:Bool)(n:ℕ):physicalWave b n 0 (1:H)≠0:=by
 intro h
 have Z:=embed_zero b
 have E:=embed_injective b (h.trans Z.symm)
 have G:selectedWave b n 0 (1:H)=spinSeed n (1:H):=by simp [selectedWave,timeWave]
 change selectedWave b n 0 (1:H)=0 at E
 rw [G] at E
 exact seed_not_zero n E

#print axioms true_field_time
#print axioms true_field_space
#print axioms original_first_zero_iff
#print axioms actual_physical_wave
#print axioms selected_wave_nonzero
end AdS5CFT4.Protected.GiantFermion
