import AdS5CFT4.Gauge.SO5UpliftWarpGeometry
/-! Actual second radial coordinate derivatives and Ricci tensor of the
three independent warp factors. The separate internal round curvature
is added from genuine angular second jets in the next leaf. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO5Uplift
open AdS5CFT4.Moduli.Localized Ix Real Filter Set
open scoped BigOperators Topology

def GammaD(a b c da db dc dda ddb ddc:ℝ):Ix→Ix→Ix→ℝ
  | r,r,r=>ddb
  | r,x i,x j=> -eta i*δ i j*E a/E b*(dda+2*(da-db)*da)
  | r,s i,s j=> -δ i j*E c/E b*(ddc+2*(dc-db)*dc)
  | x i,r,x j|x i,x j,r=>δ i j*dda
  | s i,r,s j|s i,s j,r=>δ i j*ddc
  | _,_,_=>0
theorem ratioE_jet {A B Ap:ℝ→ℝ}{u db dda:ℝ}
    (dA:HasDerivAt A (Ap u) u)(dB:HasDerivAt B db u)(ddA:HasDerivAt Ap dda u):
    HasDerivAt (fun t=> E (A t)/E (B t)*Ap t)
      (E (A u)/E (B u)*(dda+2*(Ap u-db)*Ap u)) u:=by
  apply (((E_jet dA).div (E_jet dB) (Epos _).ne').mul ddA).congr_deriv
  simp only [Pi.div_apply]
  field_simp [(Epos (A u)).ne',(Epos (B u)).ne'];ring

theorem actual_GammaD {A B C Ap Bp Cp:ℝ→ℝ}{u dda ddb ddc:ℝ}
    (dA:HasDerivAt A (Ap u) u)(dB:HasDerivAt B (Bp u) u)(dC:HasDerivAt C (Cp u) u)
    (ddA:HasDerivAt Ap dda u)(ddB:HasDerivAt Bp ddb u)(ddC:HasDerivAt Cp ddc u)
    (k i j:Ix):
    HasDerivAt (fun t=>Gamma (A t) (B t) (C t) (Ap t) (Bp t) (Cp t) k i j)
      (GammaD (A u) (B u) (C u) (Ap u) (Bp u) (Cp u) dda ddb ddc k i j) u:=by
  have qa:=ratioE_jet dA dB ddA
  have qc:=ratioE_jet dC dB ddC
  cases k<;>cases i<;>cases j<;>simp only [Gamma,GammaD]
  all_goals first
    | exact ddB
    | exact hasDerivAt_const _ _
    | exact ddA.const_mul _
    | exact ddC.const_mul _
    | skip
  all_goals first
    | rename_i i j
      have h:=qa.const_mul (-eta i*δ i j)
      convert h using 1 <;>ring
    | rename_i i j
      have h:=qc.const_mul (-δ i j)
      convert h using 1 <;>ring

theorem actual_connection_deriv {u:ℝ}(hu:u ∈ Ioo 0 π)
    {A B C Ap Bp Cp:ℝ→ℝ}{dda ddb ddc:ℝ}
    (jA:∀t∈Ioo 0 π,HasDerivAt A (Ap t) t)(jB:∀t∈Ioo 0 π,HasDerivAt B (Bp t) t)
    (jC:∀t∈Ioo 0 π,HasDerivAt C (Cp t) t)
    (ddA:HasDerivAt Ap dda u)(ddB:HasDerivAt Bp ddb u)(ddC:HasDerivAt Cp ddc u)(k i j:Ix):
    deriv (fun t=>connection A B C t k i j) u=
      GammaD (A u) (B u) (C u) (Ap u) (Bp u) (Cp u) dda ddb ddc k i j:=by
  have e:(fun t=>connection A B C t k i j)=ᶠ[𝓝 u]
      (fun t=>Gamma (A t) (B t) (C t) (Ap t) (Bp t) (Cp t) k i j):=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact actual_connection (jA t ht) (jB t ht) (jC t ht) k i j
  rw [e.deriv_eq,(actual_GammaD (jA u hu) (jB u hu) (jC u hu) ddA ddB ddC k i j).deriv]

def ricciRadial(A B C:ℝ→ℝ)(u:ℝ)(i j:Ix):ℝ:=
  sum10 (fun k=>part k (fun t=>connection A B C t k i j) u-
      part j (fun t=>connection A B C t k i k) u+
      sum10 (fun l=>connection A B C u k k l*connection A B C u l i j-
        connection A B C u k j l*connection A B C u l i k))
def rrTerm(da db dc dda ddc:ℝ):ℝ:=
  -5*(dda+da^2-db*da)-4*(ddc+dc^2-db*dc)
def xxTerm(da db dc dda:ℝ):ℝ:= -(dda+da*(5*da+4*dc-db))
def ssTerm(da db dc ddc:ℝ):ℝ:= -(ddc+dc*(5*da+4*dc-db))
def radialComponents(a b c da db dc dda ddc:ℝ):Ix→Ix→ℝ
  | r,r=>rrTerm da db dc dda ddc
  | x i,x j=>eta i*δ i j*E a/E b*xxTerm da db dc dda
  | s i,s j=>δ i j*E c/E b*ssTerm da db dc ddc
  | _,_=>0

theorem radial_components {u:ℝ}(hu:u ∈ Ioo 0 π)
    {A B C Ap Bp Cp:ℝ→ℝ}{dda ddb ddc:ℝ}
    (jA:∀t∈Ioo 0 π,HasDerivAt A (Ap t) t)(jB:∀t∈Ioo 0 π,HasDerivAt B (Bp t) t)
    (jC:∀t∈Ioo 0 π,HasDerivAt C (Cp t) t)
    (ddA:HasDerivAt Ap dda u)(ddB:HasDerivAt Bp ddb u)(ddC:HasDerivAt Cp ddc u)(i j:Ix):
    ricciRadial A B C u i j=radialComponents (A u) (B u) (C u) (Ap u) (Bp u) (Cp u) dda ddc i j:=by
  unfold ricciRadial part
  simp only [actual_connection_deriv hu jA jB jC ddA ddB ddC,actual_connection (jA u hu) (jB u hu) (jC u hu)]
  cases i<;>cases j<;>simp [sum10,radialComponents,Gamma,GammaD,rrTerm,xxTerm,ssTerm,δ,
    ite_mul,mul_ite,ite_div,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_const]
  all_goals try split_ifs
  all_goals try simp_all
  all_goals field_simp [(Epos (B u)).ne'] <;>ring
#print axioms actual_connection_deriv
#print axioms radial_components
end AdS5CFT4.Gauge.SO5Uplift
