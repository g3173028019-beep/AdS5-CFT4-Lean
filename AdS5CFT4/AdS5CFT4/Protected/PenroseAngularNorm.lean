import AdS5CFT4.Protected.RoundFiveMoments
/-! Independent exact normalization against the original full
ordinary round S5 measure: the large charge is on complex axis zero;
a first transverse holomorphic excitation is a single axis-one quantum. -/
noncomputable section
namespace AdS5CFT4.Protected.PenroseSphere
open RoundFive Finset MeasureTheory
open scoped ComplexConjugate

def occ(k l m:ℕ):Ex:=Finsupp.single 0 k+Finsupp.single 1 l+Finsupp.single 2 m
def wave(k l m:ℕ)(x:T):ℂ:=x 0^k*x 1^l*x 2^m
lemma occ_apply(k l m:ℕ):∀i:Fin 3,occ k l m i=(![k,l,m]:Fin 3→ℕ) i:=by
 intro i;fin_cases i <;>simp [occ,Finsupp.single_apply]
lemma occ_deg(k l m:ℕ):deg (occ k l m)=k+l+m:=by
 simp [deg,occ_apply,Fin.sum_univ_succ,Nat.add_assoc]
lemma occ_mult(k l m:ℕ):Gaussian.multiplicity (occ k l m)=k.factorial*l.factorial*m.factorial:=by
 simp [Gaussian.multiplicity,occ_apply,Fin.prod_univ_succ,mul_assoc]
lemma occ_wave(k l m:ℕ)(x:T):Gaussian.wave (occ k l m) (fun i=>x i)=wave k l m x:=by
 simp [Gaussian.wave,wave,occ_apply,Fin.prod_univ_succ,mul_assoc]

theorem sphere_norm(k l m:ℕ):
 (∫s:S,conj (wave k l m s.val)*wave k l m s.val ∂angular)=
   2*(Real.pi:ℂ)^3*(k.factorial:ℂ)*l.factorial*m.factorial/(k+l+m+2).factorial:=by
 have H:=coordinate_pair (n:=k+l+m) (occ k l m) (occ k l m) (by rw [occ_deg];omega)
 simp only [if_pos rfl,occ_mult,mean,flatPair,occ_wave] at H
 have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have Q:((k+l+m+2).factorial:ℂ)≠0:=by positivity
 push_cast at H ⊢
 field_simp [P,Q] at H ⊢
 linear_combination H

theorem actual_ground_norm(k:ℕ):
 (∫s:S,conj (wave k 0 0 s.val)*wave k 0 0 s.val ∂angular)=
   2*(Real.pi:ℂ)^3/((k+1:ℕ)*(k+2:ℕ)):=by
 rw [sphere_norm]
 simp only [Nat.add_zero,Nat.factorial_zero,Nat.cast_one,mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
 field_simp <;>ring

theorem actual_first_norm(k:ℕ):
 (∫s:S,conj (wave k 1 0 s.val)*wave k 1 0 s.val ∂angular)=
   2*(Real.pi:ℂ)^3/((k+1:ℕ)*(k+2:ℕ)*(k+3:ℕ)):=by
 rw [sphere_norm]
 simp only [Nat.add_zero,Nat.factorial_one,Nat.factorial_zero,Nat.cast_one,mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
 field_simp <;>ring

theorem ground_first_ratio(k:ℕ):
 (∫s:S,conj (wave k 1 0 s.val)*wave k 1 0 s.val ∂angular)=
  (∫s:S,conj (wave k 0 0 s.val)*wave k 0 0 s.val ∂angular)/(k+3:ℕ):=by
 rw [actual_first_norm,actual_ground_norm]
 push_cast
 field_simp <;>ring

#print axioms sphere_norm
#print axioms ground_first_ratio
end AdS5CFT4.Protected.PenroseSphere
