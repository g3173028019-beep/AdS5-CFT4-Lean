import AdS5CFT4.Moduli.D3DilatonVertex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The rest-frame two-particle spectral measure is obtained by
integrating positive energy bins, not by assuming a Dirac-delta
normalization. Opposite spatial momenta are the momentum-conserving
flat brane final state, ω=2p. Colour labels run in an orthonormal
real adjoint basis (N² for U(N), N²−1 for SU(N)). -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb
open Real Finset MeasureTheory Set
open scoped BigOperators
def bin (a b:ℝ):ℝ:=(2*π)^((-2):ℤ)*
  (∫ _ : ℝ in 0..2*π,(1:ℝ))*(∫ θ:ℝ in 0..π,sin θ)*
  (∫ p:ℝ in a/2..b/2,p^2/((2*p)*(2*p)))
theorem rest_phase_space {a b:ℝ}(ha:0<a)(hab:a<b):bin a b=(b-a)/(8*π) :=by
  have f: ∫ p:ℝ in a/2..b/2,p^2/((2*p)*(2*p))=∫ _:ℝ in a/2..b/2,(1/4:ℝ) :=by
    apply intervalIntegral.integral_congr;intro p hp
    rw [uIcc_of_le (by linarith :a/2≤b/2)] at hp
    have nz:p≠0:=by have := hp.1;linarith
    field_simp;ring
  rw [bin,f,integral_sin];simp only [intervalIntegral.integral_const,Real.cos_zero,Real.cos_pi,
    sub_neg_eq_add,sub_zero,smul_eq_mul,mul_one];norm_num;field_simp <;>ring

def colorVertex (d:ℕ)(κ ω:ℝ)(n:Space)(e:Fin 2→Space)(i j:Fin d)(s t:Fin 2):ℝ:=
  if i=j then vertex (sqrt 2*κ) (momentum n (ω/2)) (polarization (e s))
      (momentum (-n) (ω/2)) (polarization (e t)) else 0
def allPolarizations (d:ℕ)(κ ω:ℝ)(n:Space)(e:Fin 2→Space):ℝ:=
  ∑i,∑j,∑s,∑t,(colorVertex d κ ω n e i j s t)^2
theorem inclusive_gluons (d:ℕ)(κ ω:ℝ)(n:Space)(e:Fin 2→Space)(unit:sd n n=1)
    (perp:∀s,sd n (e s)=0)(gram:∀s t,sd (e s) (e t)=if s=t then 1 else 0):
    allPolarizations d κ ω n e=d*κ^2*ω^4 :=by
  simp only [allPolarizations,colorVertex,cm_vertex _ _ _ _ _ unit (perp _) (perp _),gram,
    mul_ite,mul_one,mul_zero,ite_pow,zero_pow (by decide : 2≠0),Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp [Finset.sum_ite_irrel,Finset.sum_ite_eq',mul_ite,ite_mul,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  ring_nf;rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)];ring

/-- Incoming one-particle flux 2ω, identical-boson factor 1/2!,
and the previously integrated two-massless-particle density. -/
theorem weak_cross_section {a b ω:ℝ}(ha:0<a)(hab:a<b)(hw:0<ω)
    (d:ℕ)(κ:ℝ)(n:Space)(e:Fin 2→Space)(unit:sd n n=1)(perp:∀s,sd n (e s)=0)
    (gram:∀s t,sd (e s) (e t)=if s=t then 1 else 0):
    1/(2*ω)*(1/2)*(bin a b/(b-a))*allPolarizations d κ ω n e=d*κ^2*ω^3/(32*π) :=by
  rw [rest_phase_space ha hab,inclusive_gluons _ _ _ _ _ unit perp gram]
  field_simp [sub_ne_zero.mpr hab.ne'];ring

#print axioms weak_cross_section
end AdS5CFT4.Moduli.Absorb
