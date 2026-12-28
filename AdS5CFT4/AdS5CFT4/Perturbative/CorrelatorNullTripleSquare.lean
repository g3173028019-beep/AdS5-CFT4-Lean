import AdS5CFT4.Perturbative.CorrelatorNullTripleMomentum

/-! The literal three-loop squared-amplitude relation before integration.
The independently supplied three-loop planar amplitude (hep-th/0505205v3
Eq.2.5 with the loop measure absorbed into κ) has two ladder and four
tennis-court orientations. The lower-loop mixed product is separate.
The factor 3! is the insertion symmetry, not the f-graph orbit order. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNullTriple
open Finset

def st(W:Dist):ℂ:=W 0 2*W 1 3

def Mone(W:Dist)(κ:ℂ)(i:Fin 7):ℂ:=st W*(κ/boxDen W 0 1 2 3 i)

def Mtwo(W:Dist)(κ:ℂ)(j k:Fin 7):ℂ:=st W*
  (W 0 2*(κ^2/hDen W 1 3 0 2 j k)+W 1 3*(κ^2/hDen W 0 2 1 3 j k))

def Mthree(W:Dist)(κ:ℂ)(i j k:Fin 7):ℂ:=st W*κ^3*
  (Lphysical W 0 2 1 3 i j k+Lphysical W 1 3 0 2 i j k+
   Tphysical W 0 2 1 3 i j k+Tphysical W 2 0 1 3 i j k+
   Tphysical W 1 3 0 2 i j k+Tphysical W 3 1 0 2 i j k)

def mixed(W:Dist)(κ:ℂ)(p:Fin 6):ℂ:=Mone W κ (ins p).1*Mtwo W κ (ins p).2.1 (ins p).2.2

def triple(W:Dist)(κ:ℂ)(p:Fin 6):ℂ:=Mthree W κ (ins p).1 (ins p).2.1 (ins p).2.2

theorem actual_lower_product(W:Dist)(κ:ℂ)(i j k:Fin 7):
    st W*κ^3*(Gphysical W 0 2 1 3 i j k+Gphysical W 1 3 0 2 i j k)=
      Mone W κ i*Mtwo W κ j k:=by
  have A:boxDen W 0 2 1 3 i=boxDen W 0 1 2 3 i:=by unfold boxDen;ring
  have B:boxDen W 1 3 0 2 i=boxDen W 0 1 2 3 i:=by unfold boxDen;ring
  unfold Gphysical Mone Mtwo st
  rw [A,B]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem one_labeling(W:Dist)(κ:ℂ)(p:Fin 6):
    st W*κ^3*(∑t:Fin 8,sourcePhysical W t p)=mixed W κ p+triple W κ p:=by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,sourcePhysical,frame,mixed,triple]
  let i:Fin 7:=(ins p).1
  let j:Fin 7:=(ins p).2.1
  let k:Fin 7:=(ins p).2.2
  change st W*κ^3*(Gphysical W 0 2 1 3 i j k+(Lphysical W 0 2 1 3 i j k+
    (Tphysical W 0 2 1 3 i j k+(Tphysical W 2 0 1 3 i j k+
    (Gphysical W 1 3 0 2 i j k+(Lphysical W 1 3 0 2 i j k+
    (Tphysical W 1 3 0 2 i j k+(Tphysical W 3 1 0 2 i j k+0))))))))=Mone W κ i*Mtwo W κ j k+Mthree W κ i j k
  rw [←actual_lower_product W κ i j k]
  unfold Mthree
  ring

def Fthree(W:Dist)(κ:ℂ):ℂ:=κ^3/6*(literalOrbit W/denominator W)

def symMixed(W:Dist)(κ:ℂ):ℂ:=(1/6)*∑p:Fin 6,mixed W κ p

def symTriple(W:Dist)(κ:ℂ):ℂ:=(1/6)*∑p:Fin 6,triple W κ p

theorem three_loop_integrand_identity(W:Dist)(S:∀i j,W i j=W j i)
    (Z:∀e∈nullEdges,W e.1 e.2=0)(N:denominator W≠0)(κ:ℂ):
    st W*Fthree W κ=symTriple W κ+symMixed W κ:=by
  unfold Fthree symMixed symTriple
  rw [actual_null_numerator W S Z,Finset.sum_comm]
  simp_rw [sum_div,actual_source_cancel W S N]
  have E:st W*(κ^3/6*(∑p:Fin 6,∑t:Fin 8,sourcePhysical W t p))=
      (1/6)*∑p:Fin 6,st W*κ^3*(∑t:Fin 8,sourcePhysical W t p):=by
    rw [←mul_sum]
    ring
  rw [E]
  simp_rw [one_labeling,sum_add_distrib]
  ring

#print axioms three_loop_integrand_identity
end AdS5CFT4.Perturbative.CorrelatorNullTriple
