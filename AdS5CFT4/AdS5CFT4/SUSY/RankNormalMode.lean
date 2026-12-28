import AdS5CFT4.SUSY.RankNormalDBI
import AdS5CFT4.Localization.D3OpenKK
/-! Selected D3--D5 slipping normal: actual determinant derivative,
then the independent S2 solid harmonic Casimir and standard AdS4
KG branch. Equal open radius sqrt(c). No coupled gauge or transverse
AdS graph fluctuations, nor quantum defect spectrum asserted. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankNormal
open Matrix Real Filter Set MvPolynomial
open scoped Topology
def radicand(q s x:ℝ)(p:V):ℝ:=
 (q^2+(d s x)^2)*(1+s/d s x*aNorm p/c q)+s*sNorm p
def density(q s x:ℝ)(p:V):ℝ:=sqrt (-(actual q s x p).det)
lemma ray_jet(q x:ℝ)(p:V):
 HasDerivAt (fun s=>radicand q s x p) (aNorm p+sNorm p-2*x^2) 0:=by
 have D:HasDerivAt (fun s=>d s x) (-x^2) 0:=by
  unfold d
  simpa using (hasDerivAt_const (0:ℝ) 1).fun_sub ((hasDerivAt_id' (0:ℝ)).mul_const (x^2))
 have A:HasDerivAt (fun s=>s/d s x) 1 0:=by
  convert (hasDerivAt_id' (0:ℝ)).div D (by simp [d]) using 1
  simp [d]
 have F:=((D.pow 2).const_add (q^2)).mul
   (((A.mul_const (aNorm p)).div_const (c q)).const_add 1)
 have H:=F.add ((hasDerivAt_id' (0:ℝ)).mul_const (sNorm p))
 apply H.congr_deriv
 simp [d]
 unfold c
 field_simp [(cpos q).ne',show (1+q^2:ℝ)≠0 by positivity] <;>ring
lemma radicand0(q x:ℝ)(p:V):radicand q 0 x p=c q:=by simp [radicand,d,c,add_comm]
theorem physical_quadratic(q x:ℝ)(p:V):
 HasDerivAt (fun s=>density q s x p)
   ((c q)^2/(2*sqrt (c q))*(aNorm p+sNorm p-2*x^2)) 0:=by
 have D:=ray_jet q x p
 have S:radicand q 0 x p≠0:=by rw [radicand0];exact (cpos q).ne'
 have H:HasDerivAt (fun s=>(c q)^2*sqrt (radicand q s x p)) _
    0:=(D.sqrt S).const_mul ((c q)^2)
 have E: (fun s=>(c q)^2*sqrt (radicand q s x p))=ᶠ[nhds 0]
     (fun s=>density q s x p):=by
  have C:ContinuousAt (fun s=>d s x) 0:=by unfold d;fun_prop
  have X:∀ᶠ s in nhds (0:ℝ), 0<d s x:=continuousAt_const.eventually_lt C (by simp [d])
  filter_upwards [X] with s h
  have Y:(d s x)^2+q^2≠0:=by positivity
  unfold density
  rw [original_determinant q s x p h.ne' Y,show ((d s x)^2+q^2)*(1+s/d s x*aNorm p/c q)+s*sNorm p=radicand q s x p by unfold radicand;ring,
    Real.sqrt_mul (by positivity),show c q^4=(c q^2)^2 by ring,Real.sqrt_sq (by positivity)]
 apply (H.congr_of_eventuallyEq E.symm).congr_deriv
 rw [radicand0]
 ring
def massSq(l:ℕ):ℝ:=(l:ℝ)*(l+1)-2
open AdS4CFT3.AngularCasimir (sphereCasimir flatLaplacian)
theorem actual_angular_mass(l:ℕ)(p:MvPolynomial (Fin 3) ℂ)
 (H:flatLaplacian p=0)(D:p.IsHomogeneous l):
 sphereCasimir p-2*p=(massSq l:ℂ) • p:=by
 rw [AdS5CFT4.Localization.D3Open.actual_S2_casimir l p H D]
 unfold massSq
 simp [Algebra.smul_def]
 push_cast
 simp only [map_ofNat]
 ring
theorem BF(l:ℕ):(-9/4:ℝ) ≤ massSq l:=by unfold massSq; nlinarith [Nat.cast_nonneg (α:=ℝ) l]
theorem standard_dimension(l:ℕ)(Δ:ℝ)(h:3/2≤Δ):
 Δ*(Δ-3)=massSq l↔Δ=(l:ℝ)+2:=by
 unfold massSq
 constructor
 · intro E
   have A:(Δ-((l:ℝ)+2))*(Δ+(l:ℝ)-1)=0:=by nlinarith
   have B:0<Δ+(l:ℝ)-1:=by linarith [Nat.cast_nonneg (α:=ℝ) l]
   exact sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_right B.ne')
 · rintro rfl;ring
#print axioms physical_quadratic
#print axioms actual_angular_mass
#print axioms standard_dimension
end AdS5CFT4.SUSY.RankNormal
