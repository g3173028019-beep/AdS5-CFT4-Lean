import AdS5CFT4.Perturbative.CorrelatorNullMatching
import AdS5CFT4.Perturbative.CorrelatorNullMomentum

/-! Actual two-loop connected correlator insertion f-graph and
its five surviving null graphs. The 1/48 and 1/2! have distinct
origins. The complete graph has 15 lines, and only the six
external distance numerators are canceled before taking the limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNull
open FourMass Finset

def point6(x:X)(y z:V ℂ):Fin 6→V ℂ:=![x 0,x 1,x 2,x 3,y,z]
def W6(x:X)(y z:V ℂ)(i j:Fin 6):ℂ:=FourMass.dist (point6 x y z i) (point6 x y z j)
def allDen6(x:X)(y z:V ℂ):ℂ:=external x*spokes x y*spokes x z*FourMass.dist y z
def fgraph2(x:X)(y z:V ℂ):ℂ:=literalOrbit (W6 x y z)/allDen6 x y z

def inserted2(x:X)(y z:V ℂ)(κ:ℂ):ℂ:=κ^2/2*external x*fgraph2 x y z
def reduced2(x:X)(y z:V ℂ)(κ:ℂ):ℂ:=
  κ^2/2*literalOrbit (W6 x y z)/(spokes x y*spokes x z*FourMass.dist y z)

private theorem extCancel (κ n E P Q C:ℂ)(H:E≠0):
    κ^2/2*E*(n/(E*P*Q*C))=κ^2/2*n/(P*Q*C):=by
  simp [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm,H]

theorem external_cancel2(x:X)(y z:V ℂ)(κ:ℂ)(E:external x≠0):
    inserted2 x y z κ=reduced2 x y z κ:=by
  exact extCancel κ _ _ _ _ _ E

theorem W6_sym(x:X)(y z:V ℂ):∀i j,W6 x y z i j=W6 x y z j i:=
    fun _ _=>FourMass.dist_symm _ _

theorem W6_null(x:X)(y z:V ℂ)(N:nullEdge x):∀e∈deadKey,W6 x y z e.1 e.2=0:=by
  obtain ⟨A,B,C,D⟩:=N
  intro e E
  simp [deadKey] at E
  rcases E with rfl|rfl|rfl|rfl
  · exact A
  · exact B
  · exact C
  · exact (FourMass.dist_symm (x 0) (x 3)).trans D

def Dy(x:X)(y:V ℂ)(i:Fin 4):ℂ:=FourMass.dist (x i) y

theorem actual_five_numerators(x:X)(y z:V ℂ)(N:nullEdge x):
    literalOrbit (W6 x y z)=
      sInv x*tInv x*FourMass.dist y z+
      sInv x*(Dy x y 1*Dy x z 3+Dy x z 1*Dy x y 3)+
      tInv x*(Dy x y 0*Dy x z 2+Dy x z 0*Dy x y 2):=by
  rw [actual_live_orbit (W6 x y z) (W6_sym x y z) (W6_null x y z N)]
  norm_num [Fin.sum_univ_succ,goodKey,Finset.prod_insert,Finset.prod_singleton,
    W6,point6,Dy,sInv,tInv]
  ring

def canceledRatio2(h:Harm)(x:X)(y z:V ℂ)(κ:ℂ):ℂ:=
    2*(Rpoly h x/HP h)*reduced2 x y z κ

def corr2(h:Harm)(x:X)(y z:V ℂ)(κ₀ κ₁:ℂ)(dA:ℕ):ℂ:=
    2*((dA:ℂ)*κ₀^4)*(Rpoly h x/adj x)*inserted2 x y z κ₁

theorem actual_offshell_ratio2(h:Harm)(x:X)(y z:V ℂ)(κ₀ κ₁:ℂ)(dA:ℕ)
    (C:(dA:ℂ)≠0)(K:κ₀≠0)(H:HP h≠0)(E:external x≠0):
    corr2 h x y z κ₀ κ₁ dA/born (edgeCov h x κ₀) dA=canceledRatio2 h x y z κ₁:=by
  have D:adj x≠0:=fun Z=>E (by simp [external,Z])
  rw [corr2,external_cancel2 x y z κ₁ E,born_physical,canceledRatio2]
  field_simp [C,K,H,D]

#print axioms actual_five_numerators
#print axioms actual_offshell_ratio2
end AdS5CFT4.Perturbative.CorrelatorNull
