import AdS5CFT4.Moduli.D3AngularSeries

/-! The full tower of S⁵ multipoles is six-dimensionally harmonic as
an actual multivariable polynomial, including every trace subtraction.
Prove the Green PDE per coefficient using its true denominator, without
assuming the spherical eigenvalue or checking a finite set of spins. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Angular
open Finset
open scoped BigOperators Polynomial
def formalLap (a:F):F:=∑i,der i (der i a)
theorem formal_Laplacian_rule (d f:F) :
    d^2*formalLap (d^2*f)-4*d*(∑i,der i d*der i (d^2*f)) =
    d^4*formalLap f+(2*d^3*formalLap d-6*d^2*(∑i,(der i d)^2))*f := by
  have eq(i:Fin 6) :
      d^2*der i (der i (d^2*f))-(4*d)*(der i d*der i (d^2*f)) =
      d^4*der i (der i f)+(2*d^3*der i (der i d)-6*d^2*(der i d)^2)*f := by
    simp only [formal_mul,formal_sq,map_add,derf2,zero_mul,add_zero]; ring
  have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _↦eq i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum] at h
  exact h

theorem harmonic_all (p:Polar) (n:ℕ) : AdS4CFT3.AngularCasimir.flatLaplacian (G p n)=0 := by
  let d:=D p
  let f:=approxG n (linear p) (rad2 p)
  have base:T^(n+1) ∣ 1-d^2*f:=approx_remainder n (linear p) (rad2 p)
  have h1(i:Fin 6):T^(n+1) ∣ der i (d^2*f) := by
    have z:T^(n+1) ∣ -(der i (d^2*f)):=by simpa only [map_sub,Derivation.map_one_eq_zero,zero_sub] using preserves_adic base i
    rcases z with ⟨w,hw⟩; exact ⟨-w,by linear_combination (norm:=ring_nf) -hw⟩
  have h2:T^(n+1) ∣ formalLap (d^2*f):=Finset.dvd_sum fun i _↦preserves_adic (h1 i) i
  have cross:T^(n+1) ∣ ∑i,der i d*der i (d^2*f):=Finset.dvd_sum fun i _↦dvd_mul_of_dvd_right (h1 i) _
  have h₃:T^(n+1) ∣ d^2*formalLap (d^2*f)-4*d*(∑i,der i d*der i (d^2*f)) :=
    dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right cross _)
  have cancel:2*d^3*formalLap d-6*d^2*(∑i,(der i d)^2)=0 := by
    change 2*(D p)^3*(∑i,der i (der i (D p)))-6*(D p)^2*(∑i,(der i (D p))^2)=0
    rw [lapD,grad_identity]; ring
  rw [formal_Laplacian_rule,cancel,zero_mul,add_zero] at h₃
  have final:T^(n+1) ∣ formalLap f := by
    convert dvd_add (dvd_mul_of_dvd_right h₃ (f^2))
      (dvd_mul_of_dvd_left base ((1+d^2*f)*formalLap f)) using 1 <;> ring
  have co: (formalLap f).coeff n=0 := (Polynomial.X_pow_dvd_iff.mp final) n (by omega)
  simpa only [formalLap,Polynomial.finsetSum_coeff,coeff_der,AdS4CFT3.AngularCasimir.flatLaplacian,G,gegen,f] using co

#print axioms harmonic_all
end AdS5CFT4.Moduli.Multipoles.Angular
