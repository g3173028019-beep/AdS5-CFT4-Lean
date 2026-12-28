import AdS5CFT4.Moduli.D3VolumeWarpRadial
/-! Genuine intrinsic angular correction from the existing round sphere
graph derivatives. No round curvature term is assumed as an extra
source; angular inverse first derivatives vanish at the chart origin
and the actual second jets yield 4δ_ij. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Localized Ix Real
open scoped BigOperators

def angMetricJet(c:ℝ)(y:Ang 5)(k i j:Ix):ℝ:=match k,i,j with
  | s k,s i,s j=>E c*graphJet y k i j
  | _,_,_=>0
def angSecond(c:ℝ)(l k i j:Ix):ℝ:=match l,k,i,j with
  | s l,s k,s i,s j=>E c*graphSecond k l i j
  | _,_,_,_=>0
theorem actual_angSecond(c:ℝ)(l:Fin 5)(k i j:Ix):
    HasDerivAt (fun t=>angMetricJet c (ypath (0:Ang 5) l t) k i j)
      (angSecond c (s l) k i j) 0:=by
  cases k<;>cases i<;>cases j<;>simp only [angMetricJet,angSecond]
  all_goals first | exact hasDerivAt_const _ _ | exact (graphSecond_actual _ _ _ _).const_mul _
def angGammaD(a b c:ℝ)(l k i j:Ix):ℝ:=
  sum10 (fun p=>ginv a b c k p/2*(angSecond c l i p j+
    angSecond c l j p i-angSecond c l p i j))
def intrinsicD(l k i j:Ix):ℝ:=match l,k,i,j with
  | s l,s k,s i,s j=>(graphSecond i l k j+graphSecond j l k i-graphSecond k l i j)/2
  | _,_,_,_=>0
theorem angular_Gamma_actual(a b c:ℝ)(l k i j:Ix):
    angGammaD a b c l k i j=intrinsicD l k i j:=by
  unfold angGammaD
  cases l<;>cases k<;>cases i<;>cases j<;>simp [angSecond,intrinsicD,ginv,sum10,δ,
    ite_mul,mul_ite,ite_div,Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals field_simp [(Epos c).ne'] <;>ring

def ricciAng(a b c:ℝ)(i j:Ix):ℝ:=
  sum10 (fun k=>angGammaD a b c k k i j-angGammaD a b c j k i k)
def angularComponents:Ix→Ix→ℝ
  | s i,s j=>4*δ i j
  | _,_=>0
theorem angular_Ricci_actual(a b c:ℝ)(i j:Ix):
    ricciAng a b c i j=angularComponents i j:=by
  unfold ricciAng
  simp only [angular_Gamma_actual]
  cases i<;>cases j<;>simp [sum10,intrinsicD,angularComponents]
  rename_i i j
  have e:=intrinsic_round i j
  norm_num at e
  rw [←e]
  unfold intrinsicRicci
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold graphSecond
  ring

def ricci(A B C:ℝ→ℝ)(u:ℝ)(i j:Ix):ℝ:=
  ricciRadial A B C u i j+ricciAng (A u) (B u) (C u) i j
theorem all_Ricci_components {R u:ℝ}(hu:R<u)
    {A B C Ap Bp Cp:ℝ→ℝ}{dda ddb ddc:ℝ}
    (jA:∀t>R,HasDerivAt A (Ap t) t)(jB:∀t>R,HasDerivAt B (Bp t) t)
    (jC:∀t>R,HasDerivAt C (Cp t) t)
    (ddA:HasDerivAt Ap dda u)(ddB:HasDerivAt Bp ddb u)(ddC:HasDerivAt Cp ddc u)(i j:Ix):
    ricci A B C u i j=
      radialComponents (A u) (B u) (C u) (Ap u) (Bp u) (Cp u) dda ddc i j+angularComponents i j:=by
  unfold ricci
  rw [radial_components hu jA jB jC ddA ddB ddC,angular_Ricci_actual]

def ricciMixed(A B C:ℝ→ℝ)(u:ℝ)(i j:Ix):ℝ:=
  sum10 (fun k=>ginv (A u) (B u) (C u) i k*ricci A B C u k j)
def mixedComponents(b c da db dc dda ddc:ℝ):Ix→Ix→ℝ
  | r,r=>rrTerm da db dc dda ddc/E b
  | x i,x j=>δ i j*xxTerm da db dc dda/E b
  | s i,s j=>δ i j*(ssTerm da db dc ddc/E b+4/E c)
  | _,_=>0
theorem actual_mixed_Ricci {R u:ℝ}(hu:R<u)
    {A B C Ap Bp Cp:ℝ→ℝ}{dda ddb ddc:ℝ}
    (jA:∀t>R,HasDerivAt A (Ap t) t)(jB:∀t>R,HasDerivAt B (Bp t) t)
    (jC:∀t>R,HasDerivAt C (Cp t) t)
    (ddA:HasDerivAt Ap dda u)(ddB:HasDerivAt Bp ddb u)(ddC:HasDerivAt Cp ddc u)(i j:Ix):
    ricciMixed A B C u i j=
      mixedComponents (B u) (C u) (Ap u) (Bp u) (Cp u) dda ddc i j:=by
  unfold ricciMixed
  simp only [all_Ricci_components hu jA jB jC ddA ddB ddC]
  cases i<;>cases j<;>simp [sum10,ginv,radialComponents,angularComponents,mixedComponents,δ,
    ite_mul,mul_ite,ite_div,Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals try split_ifs
  all_goals try simp_all
  all_goals field_simp [(Epos (A u)).ne',(Epos (B u)).ne',(Epos (C u)).ne']
  all_goals simp only [eta]
  all_goals split_ifs <;>ring

#print axioms actual_angSecond
#print axioms angular_Ricci_actual
#print axioms actual_mixed_Ricci
end AdS5CFT4.Moduli.VolumeWarp
