import AdS5CFT4.SUSY.HooftLineDisplacementSphere
/-! The actual measured sphere averages used in improvement
are linear on the finite separable normal modes, with
integrability explicitly justified by continuous factors.
Not a postulated averaged isotropy formula. -/
noncomputable section
open Matrix BigOperators MeasureTheory
namespace AdS5CFT4.SUSY.HooftLine
lemma sphere_separable_const(A T:ℝ→ℝ):
 sphereIntegral (fun u φ=>A u*T φ)=
 (∫u in (0:ℝ)..1,A u)*(∫φ in (0:ℝ)..(2*Real.pi),2*T φ):=by
 unfold sphereIntegral
 have E:∀u:ℝ,(∫φ in (0:ℝ)..(2*Real.pi),2*(A u*T φ))=
  A u*(∫φ in (0:ℝ)..(2*Real.pi),2*T φ):=by
   intro u
   rw [show (fun φ=>2*(A u*T φ))=fun φ=>A u*(2*T φ) by funext φ;ring,
    intervalIntegral.integral_const_mul]
 simp_rw [E,intervalIntegral.integral_mul_const]
theorem sphere_separable_sum {I:Type*}[Fintype I](A T:I→ℝ→ℝ)
 (HA:∀i,Continuous (A i))(HT:∀i,Continuous (T i)):
 sphereIntegral (fun u φ=>∑i:I,A i u*T i φ)=∑i:I,sphereIntegral (fun u φ=>A i u*T i φ):=by
 unfold sphereIntegral
 have E:∀u:ℝ,(∫φ in (0:ℝ)..(2*Real.pi),2*(∑i:I,A i u*T i φ))=
  ∑i:I,A i u*(∫φ in (0:ℝ)..(2*Real.pi),2*T i φ):=by
   intro u
   have F:(fun φ=>2*(∑i:I,A i u*T i φ))=fun φ=>∑i:I,A i u*(2*T i φ):=by
    funext φ;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
   rw [F,intervalIntegral.integral_finsetSum]
   · simp_rw [intervalIntegral.integral_const_mul]
   · intro i _
     exact (continuous_const.mul (continuous_const.mul (HT i))).intervalIntegrable _ _
 simp_rw [E]
 rw [intervalIntegral.integral_finsetSum]
 · simp_rw [intervalIntegral.integral_mul_const]
   apply Finset.sum_congr rfl;intro i _
   have H:sphereIntegral (fun u φ=>A i u*T i φ)=_:=sphere_separable_const (A i) (T i)
   exact H.symm
 · intro i _
   exact ((HA i).mul continuous_const).intervalIntegrable _ _
lemma amp_cont(i:Fin 3):Continuous (fun u=>amp u i):=by
 fin_cases i <;>simp [amp,ρ,w] <;>fun_prop
lemma trig_cont(i:Fin 3):Continuous (fun φ=>trig φ i):=by
 fin_cases i <;>simp [trig] <;>fun_prop
abbrev MomentSlot:=Unit⊕(Fin 3⊕(Fin 3×Fin 3))
def normAmp(c:ℝ)(a:Fin 3→ℝ)(B:Fin 3→Fin 3→ℝ):MomentSlot→ℝ→ℝ
 | .inl _,_=>c
 | .inr (.inl i),u=>a i*amp u i
 | .inr (.inr (i,j)),u=>B i j*amp u i*amp u j
def normTrig:MomentSlot→ℝ→ℝ
 | .inl _,_=>1
 | .inr (.inl i),φ=>trig φ i
 | .inr (.inr (i,j)),φ=>trig φ i*trig φ j
lemma normAmp_cont(c:ℝ)(a:Fin 3→ℝ)(B:Fin 3→Fin 3→ℝ)(i:MomentSlot):Continuous (normAmp c a B i):=by
 rcases i with _|i
 · exact continuous_const
 · rcases i with i|⟨i,j⟩
   · exact continuous_const.mul (amp_cont i)
   · exact (continuous_const.mul (amp_cont i)).mul (amp_cont j)
lemma normTrig_cont(i:MomentSlot):Continuous (normTrig i):=by
 rcases i with _|i
 · exact continuous_const
 · rcases i with i|⟨i,j⟩
   · exact trig_cont i
   · exact (trig_cont i).mul (trig_cont j)
def spherePoly(c:ℝ)(a:Fin 3→ℝ)(B:Fin 3→Fin 3→ℝ)(u φ:ℝ):ℝ:=
 c+(∑i:Fin 3,a i*n u φ i)+(∑i:Fin 3,∑j:Fin 3,B i j*n u φ i*n u φ j)
theorem actual_sphere_poly(c:ℝ)(a:Fin 3→ℝ)(B:Fin 3→Fin 3→ℝ):
 sphereIntegral (spherePoly c a B)=4*Real.pi*c+(4*Real.pi/3)*(∑i:Fin 3,B i i):=by
 have E:spherePoly c a B=(fun u φ=>∑i:MomentSlot,normAmp c a B i u*normTrig i φ):=by
  funext u φ
  unfold spherePoly
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_prod_type,normAmp,normTrig,mul_one,n_split]
  rw [add_assoc]
  congr 1
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl;intro i _;ring
  · apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
 rw [E,sphere_separable_sum _ _ (normAmp_cont c a B) normTrig_cont]
 simp only [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_prod_type]
 have H:∀x:ℝ,∀f:ℝ→ℝ→ℝ,sphereIntegral (fun u φ=>x*f u φ)=x*sphereIntegral f:=by
  intro x f;unfold sphereIntegral
  simp_rw [show ∀u φ,2*(x*f u φ)=x*(2*f u φ) by intros;ring,intervalIntegral.integral_const_mul]
 have F:∀i:Fin 3,sphereIntegral (fun u φ=>normAmp c a B (.inr (.inl i)) u*normTrig (.inr (.inl i)) φ)=0:=by
  intro i;change sphereIntegral (fun u φ=>a i*amp u i*trig φ i)=0
  rw [show (fun u φ=>a i*amp u i*trig φ i)=fun u φ=>a i*n u φ i by funext u φ;rw [n_split];ring,H,actual_sphere_first,mul_zero]
 have G:∀i j:Fin 3,sphereIntegral (fun u φ=>normAmp c a B (.inr (.inr (i,j))) u*normTrig (.inr (.inr (i,j))) φ)=
  B i j*(4*Real.pi/3*kr3 i j):=by
  intro i j
  change sphereIntegral (fun u φ=>B i j*amp u i*amp u j*(trig φ i*trig φ j))=_
  rw [show (fun u φ=>B i j*amp u i*amp u j*(trig φ i*trig φ j))=fun u φ=>B i j*(n u φ i*n u φ j) by funext u φ;rw [n_split,n_split];ring,H,actual_sphere_second]
 simp_rw [F,G]
 change sphereIntegral (fun u φ=>c*1)+((∑_:Fin 3,(0:ℝ))+(∑i:Fin 3,∑j:Fin 3,B i j*(4*Real.pi/3*kr3 i j)))=_
 rw [H,actual_sphere_total]
 simp only [Finset.sum_const_zero,add_zero,Finset.mul_sum]
 have J:∀i:Fin 3,(∑j:Fin 3,B i j*(4*Real.pi/3*kr3 i j))=(4*Real.pi/3)*B i i:=by
  intro i;fin_cases i <;>simp [kr3,Fin.sum_univ_three] <;>ring
 simp_rw [J]
 ring
#print axioms sphere_separable_sum
#print axioms actual_sphere_poly
end AdS5CFT4.SUSY.HooftLine
