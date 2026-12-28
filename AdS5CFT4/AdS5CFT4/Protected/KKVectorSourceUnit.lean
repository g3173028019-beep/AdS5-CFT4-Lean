import AdS5CFT4.Protected.KKVectorMixedAction
import AdS5CFT4.Protected.RoundFiveMoments
import AdS5CFT4.Moduli.D3Newton
/-! Recovery reconstruction (source and normalization).
The SO(2) angular Killing field rotates the first complex Cartesian
coordinate; its geometric squared norm is |Z₀|². The actual spherical
measure and the ten-dimensional mixed quadratic action independently
fix the massless source normalization. The free SYM value is compared
only at the end. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.RVector
open Real RoundFive MeasureTheory
open scoped ComplexConjugate
def lengthSq(s:S):ℂ:=conj (s.val 0)*s.val 0
def newton (L G:ℝ):ℝ:=L^3/(16*π*G)
theorem true_mean:mean lengthSq=1/3:=by
 let e:Ex:=Finsupp.single 0 1
 have d:deg e=1:=by norm_num [deg,e,Fin.sum_univ_three,Finsupp.single_apply]
 have H:=coordinate_pair (n:=1) e e (by omega)
 have q:∀s:S,flatPair e e s.val=lengthSq s:=by
  intro s;norm_num [flatPair,Gaussian.wave,e,lengthSq,Fin.prod_univ_three,Finsupp.single_apply]
 simp_rw [q] at H
 norm_num [e,Gaussian.multiplicity,Fin.prod_univ_three,Finsupp.single_apply] at H
 exact H
/-- The off-diagonal metric from the original fibre ds²=gφφ(dφ+Bdx)². -/
def gaugedFibre (θ B dx dφ:ℝ):ℝ:=sin θ^2*(dφ+B*dx)^2
theorem fibre_gauge (θ B ω dx dφ:ℝ):
 gaugedFibre θ (B+ω) dx (dφ-ω*dx)=gaugedFibre θ B dx dφ ∧
 gaugedFibre θ B 1 1-gaugedFibre θ B 1 0-gaugedFibre θ B 0 1=2*oneForm θ*B:=by
 constructor
 · unfold gaugedFibre;ring
 · unfold gaugedFibre oneForm;ring
theorem only_pure(B P:ℝ):mass 8 B P=0 ↔ P= -B/8:=by
 rw [show mass 8 B P=8*(B+8*P)^2 by unfold mass;ring,mul_eq_zero]
 norm_num;constructor <;>intro h <;>linarith
theorem kinetic_on_branch (F:ℝ):kinetic 8 F (-F/8)=3*F^2/4:=by unfold kinetic;ring
def reducedVector (K F:ℝ):ℝ:=K*(mean (fun s=>lengthSq s*((kinetic 8 F (-F/8):ℝ):ℂ))).re
theorem measured_kinetic(K F:ℝ):reducedVector K F=K*F^2/4:=by
 have h:mean (fun s=>lengthSq s*((kinetic 8 F (-F/8):ℝ):ℂ))=mean lengthSq*((kinetic 8 F (-F/8):ℝ):ℂ):=by
  unfold mean;rw [integral_mul_const];ring
 rw [reducedVector,h,true_mean,kinetic_on_branch]
 norm_num [←Complex.ofReal_pow,Complex.mul_re] <;>ring
def inverseCoupling(L G:ℝ):ℝ:=4*reducedVector (newton L G) 1
theorem physical_source {gs α L G10 G r:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)
 (hG:0<G)(hr:0<r)(N:ℕ)
 (flux:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:Moduli.EHZeroModeMatches L G10 G):
 inverseCoupling L G=(N:ℝ)^2/(8*π^2) ∧
 (6/π^2)*inverseCoupling L G=3*(N:ℝ)^2/(4*π^4):=by
 have E:=Moduli.D3_five_newton_factor hg ha hl ht hG hr N flux iib red
 have E':newton L G=(N:ℝ)^2/(8*π^2):=by
  calc newton L G=(π*L^3/(8*G))/(2*π^2):=by unfold newton;field_simp [pi_ne_zero,hG.ne'];ring
       _=_:=by rw [E];ring
 have h:inverseCoupling L G=(N:ℝ)^2/(8*π^2):=by rw [inverseCoupling,measured_kinetic,E'];ring
 refine ⟨h,?_⟩;rw [h];ring
end AdS5CFT4.Protected.KK.RVector
#print axioms AdS5CFT4.Protected.KK.RVector.true_mean
#print axioms AdS5CFT4.Protected.KK.RVector.physical_source
