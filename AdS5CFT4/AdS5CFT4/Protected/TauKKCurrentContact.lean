import AdS5CFT4.Protected.ContactMarkedRead
/-! The actual two equal-dimensional scalar derivatives with a massless
vector insertion at infinity. Both marked D integrals converge independently.
Here p is the *physical* dimension, not the internal harmonic degree. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.TauCurrent
open Real MeasureTheory Set Witten Witten.Contact

def markData(p:ℝ)(hp:2<p):Data 4:=
 ⟨p-1,1,2,by linarith,by norm_num,by norm_num,by norm_num;linarith⟩

lemma mark_coefficient {p:ℝ}(hp:2<p):
 ((markData p hp).q/((markData p hp).q+(markData p hp).r))*
 contactCoefficient (markData p hp)=π^2/(12*p*(p-1)):=by
 have h₁:0<p-1:=by linarith
 have h₂:0<p:=by linarith
 unfold contactCoefficient markData Data.a Data.b Data.c Data.u
 norm_num [Gamma_nat_eq_factorial]
 rw [show p-1+2=p+1 by ring,Gamma_add_one h₂.ne',
     show Gamma p=(p-1)*Gamma (p-1) by simpa using Gamma_add_one h₁.ne']
 -- the two adjacent real Gamma recurrences, all at positive arguments
 field_simp [h₁.ne',h₂.ne',(Gamma_pos_of_pos h₁).ne',(Gamma_pos_of_pos h₂).ne'] <;> ring

def mark(p:ℝ)(hp:2<p)(a b:E 4)(i:Fin 4)(Z:Point 4):ℝ:=
 (Z.2 i-a i)*frameDensity (markData p hp) a b Z

theorem marked_integral {p:ℝ}(hp:2<p){a b:E 4}(ab:a≠b)(i:Fin 4):
 Integrable (mark p hp a b i) (halfSpace 4) ∧
 (∫ Z,mark p hp a b i Z ∂halfSpace 4)=
 π^2/(12*p*(p-1))*(b i-a i)*(dist a b)^(-2*(p-1)):=by
 have h:1/2<(markData p hp).p:=by dsimp [markData];linarith
 constructor
 · exact Mark.markedFrameL1 _ h ab i
 · simp only [mark]
   rw [Mark.actual_mark _ h ab i,mul_assoc (b i-a i),mark_coefficient hp]
   simp only [markData]
   ring

def signedDensity(p:ℝ)(hp:2<p)(a b:E 4)(i:Fin 4)(Z:Point 4):ℝ:=
 2*p*(mark p hp a b i Z-mark p hp b a i Z)

theorem measured_current {p:ℝ}(hp:2<p){a b:E 4}(ab:a≠b)(i:Fin 4):
 Integrable (signedDensity p hp a b i) (halfSpace 4) ∧
 (∫ Z,signedDensity p hp a b i Z ∂halfSpace 4)=
 π^2/(3*(p-1))*(b i-a i)*(dist a b)^(-2*(p-1)):=by
 obtain ⟨L,V⟩:=marked_integral hp ab i
 obtain ⟨L',V'⟩:=marked_integral hp ab.symm i
 refine ⟨(L.sub L').const_mul _,?_⟩
 simp only [signedDensity,integral_const_mul]
 rw [integral_sub L L',V,V',dist_comm b a]
 field_simp [show p≠0 by linarith,show p-1≠0 by linarith] <;> ring

#print axioms measured_current
end AdS5CFT4.Protected.KK.TauCurrent
