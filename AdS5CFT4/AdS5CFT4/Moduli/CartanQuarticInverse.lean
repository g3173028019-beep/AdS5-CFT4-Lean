import AdS5CFT4.Moduli.CoulombMultiPhotonPairs
import AdS5CFT4.Moduli.CoulombDistanceIsometry
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.CartanQuarticInverse
open MultiPhoton StaticForce DistanceGeometry Real Finset Filter Set
open scoped BigOperators Topology

def marker {N:ℕ}(a i:Fin N):ℝ:=if i=a then 1 else 0
def oneProbe {N:ℕ}(a:Fin N)(i:Fin N):ℝ:=marker a i-(N:ℝ)⁻¹
def pairProbe {N:ℕ}(r:RootPair N):Fin N→ℝ:=root r.1.1 r.1.2
lemma oneProbe_traceless {N:ℕ}(a:Fin N):∑i,oneProbe a i=0:=by
  have Nn : (N:ℝ)≠0:=by exact_mod_cast (show N≠0 by have := a.isLt; omega)
  simp [oneProbe,marker,sum_sub_distrib,Nn]
lemma pairProbe_traceless {N:ℕ}(r:RootPair N):∑i,pairProbe r i=0:=root_traceless _ _

def amp {N:ℕ}(B:Fin N→ℝ)(r:RootPair N):ℝ:=StaticForce.dot (root r.1.1 r.1.2) B
lemma amp_diff {N:ℕ}(B:Fin N→ℝ)(r:RootPair N):amp B r=B r.1.1-B r.1.2:=root_pair _ _ _
lemma amp_one {N:ℕ}(a:Fin N)(r:RootPair N):amp (oneProbe a) r=marker a r.1.1-marker a r.1.2:=by
  rw [amp_diff];unfold oneProbe;ring
lemma amp_pair {N:ℕ}(r s:RootPair N):amp (pairProbe r) s=root r.1.1 r.1.2 s.1.1-root r.1.1 r.1.2 s.1.2:=amp_diff _ _
/-- Actual fourth powers of every original root charge: exactly the
chosen unordered pair contributes to this contrast. -/
lemma local_contrast {N:ℕ}{a b i j:Fin N}(ab:a<b)(ij:i<j):
    (root a b i-root a b j)^4-(marker a i-marker a j)^4-(marker b i-marker b j)^4 =
      if i=a ∧ j=b then 14 else 0:=by
  unfold root marker
  split_ifs <;> norm_num at * <;> omega

def coefficient {N:ℕ}(w:RootPair N→ℝ)(B:Fin N→ℝ):ℝ:=∑r,w r*(amp B r)^4
def pairContrast {N:ℕ}(Q:(Fin N→ℝ)→ℝ)(r:RootPair N):ℝ:=Q (pairProbe r)-Q (oneProbe r.1.1)-Q (oneProbe r.1.2)
lemma endpoints_eq {N:ℕ}(r s:RootPair N):(s.1.1=r.1.1 ∧ s.1.2=r.1.2)↔s=r:=by
  constructor
  · intro h;apply Subtype.ext;apply Prod.ext <;> tauto
  · rintro rfl;exact ⟨rfl,rfl⟩
theorem actual_contrast {N:ℕ}(w:RootPair N→ℝ)(r:RootPair N):
    pairContrast (coefficient w) r=14*w r:=by
  unfold pairContrast coefficient
  rw [←sum_sub_distrib,←sum_sub_distrib]
  have E(s:RootPair N):w s*(amp (pairProbe r) s)^4-w s*(amp (oneProbe r.1.1) s)^4-w s*(amp (oneProbe r.1.2) s)^4=
      if s=r then 14*w r else 0:=by
    calc
      _=w s*((amp (pairProbe r) s)^4-(amp (oneProbe r.1.1) s)^4-(amp (oneProbe r.1.2) s)^4):=by ring
      _=_:=by rw [amp_pair,amp_one,amp_one,local_contrast r.property s.property];simp only [endpoints_eq r s];split_ifs with h <;> simp [h,mul_comm]
  simp_rw [E];simp

def massWeight {N:ℕ}(g:ℝ)(x:Positions N)(r:RootPair N):ℝ:=
  1/(16*π^2*physicalMass g x r.1.1 r.1.2 ^ 4)
def quartic {N:ℕ}(g:ℝ)(x:Positions N): (Fin N→ℝ)→ℝ := coefficient (massWeight g x)
theorem measured_pair_weight {N:ℕ}(g:ℝ)(x:Positions N)(r:RootPair N):
    pairContrast (quartic g x) r=14/(16*π^2*physicalMass g x r.1.1 r.1.2 ^4):=by
  rw [quartic,actual_contrast,massWeight];ring
lemma weight_mass_injective {N:ℕ}{g:ℝ}(gp:0<g)(x y:Positions N)(r:RootPair N)
    (h:massWeight g x r=massWeight g y r):
    physicalMass g x r.1.1 r.1.2=physicalMass g y r.1.1 r.1.2:=by
  have E:=inv_injective (by simpa [massWeight,one_div] using h :
      (16*π^2*physicalMass g x r.1.1 r.1.2^4)⁻¹=(16*π^2*physicalMass g y r.1.1 r.1.2^4)⁻¹)
  have P:=mul_left_cancel₀ (by positivity: (16*π^2:ℝ)≠0) E
  exact (pow_left_inj₀ (by rw [norm_point_mass gp];positivity) (by rw [norm_point_mass gp];positivity) (by norm_num:4≠0)).mp P
/-- Labeled Cartan sources, no distinct-mass threshold assumption. -/
theorem actual_finite_geometry {N:ℕ}{g:ℝ}(gp:0<g)(x y:Positions N)(o:Fin N)
    (h:∀r:RootPair N,pairContrast (quartic g x) r=pairContrast (quartic g y) r):
    ∃O:D3Transverse ≃ₗᵢ[ℝ] D3Transverse,∀a,point y a=point y o+O (point x a-point x o):=by
  have M(r:RootPair N):physicalMass g x r.1.1 r.1.2=physicalMass g y r.1.1 r.1.2:=by
    apply weight_mass_injective gp x y r
    have H:=h r
    change pairContrast (coefficient (massWeight g x)) r=pairContrast (coefficient (massWeight g y)) r at H
    rw [actual_contrast,actual_contrast] at H;linarith
  apply labeled_mass_recovers_vacuum gp x y o
  intro a b
  rcases lt_trichotomy a b with hab|hab|hab
  · exact M ⟨(a,b),hab⟩
  · subst b; simp [norm_point_mass gp]
  · calc
      physicalMass g x a b = physicalMass g x b a := by rw [norm_point_mass gp,norm_point_mass gp,norm_sub_rev]
      _ = physicalMass g y b a := M ⟨(b,a),hab⟩
      _ = physicalMass g y a b := by rw [norm_point_mass gp,norm_point_mass gp,norm_sub_rev]

/-- Measured physical four-derivative response. hF is the actual
small common field scaling limit proven independently for the
original finite W loop and for classical pairwise D3 exchange. -/
def readQuartic {N:ℕ}(F:(Fin N→ℝ)→ℝ→ℝ)(B:Fin N→ℝ):ℝ:=
    limUnder (𝓝[≠](0:ℝ)) (fun ε=>F B ε/ε^4)
theorem physical_read {N:ℕ}(g:ℝ)(x:Positions N)(F:(Fin N→ℝ)→ℝ→ℝ)
    (hF:∀B,Tendsto (fun ε=>F B ε/ε^4) (𝓝[≠]0) (𝓝 (quartic g x B))):
    ∀B,readQuartic F B=quartic g x B:=fun B=>(hF B).limUnder_eq
theorem actual_two_response_geometry {N:ℕ}{g:ℝ}(gp:0<g)(x y:Positions N)(o:Fin N)
    (F G:(Fin N→ℝ)→ℝ→ℝ)
    (hF:∀B,Tendsto (fun ε=>F B ε/ε^4) (𝓝[≠]0) (𝓝 (quartic g x B)))
    (hG:∀B,Tendsto (fun ε=>G B ε/ε^4) (𝓝[≠]0) (𝓝 (quartic g y B)))
    (ones:∀a,readQuartic F (oneProbe a)=readQuartic G (oneProbe a))
    (pairs:∀r:RootPair N,readQuartic F (pairProbe r)=readQuartic G (pairProbe r)):
    ∃O:D3Transverse ≃ₗᵢ[ℝ] D3Transverse,∀a,point y a=point y o+O (point x a-point x o):=by
  apply actual_finite_geometry gp x y o
  intro r
  have H:=physical_read g x F hF;have I:=physical_read g y G hG
  have E:=pairs r;have A:=ones r.1.1;have B:=ones r.1.2
  rw [H,I] at E A B
  unfold pairContrast;rw [E,A,B]
#print axioms actual_contrast
#print axioms measured_pair_weight
#print axioms actual_finite_geometry
#print axioms actual_two_response_geometry
end AdS5CFT4.Moduli.CartanQuarticInverse
