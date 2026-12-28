import AdS5CFT4.Protected.NormalizedWittenThree
import AdS5CFT4.Perturbative.HHLMarginalWard
noncomputable section
namespace AdS5CFT4.Protected.MarginalMassDerivative
open Real MeasureTheory Filter
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Perturbative.HHL (wardError marginal_diagonal_iff)
open scoped Topology

def massData(a:ℝ)(ha:2<a):Data 4:=⟨a-2,2,2,by linarith,by norm_num,by norm_num,by norm_num;linarith⟩
lemma dims(a:ℝ)(ha:2<a):(massData a ha).a=a∧(massData a ha).b=a∧(massData a ha).c=4∧(massData a ha).u=a:=by
 unfold massData Data.a Data.b Data.c Data.u;push_cast
 exact ⟨by ring,by ring,by ring,by ring⟩
theorem actual_mass_contact(a:ℝ)(ha:2<a):contactCoefficient (massData a ha)=π^2/(12*(a-1)*(a-2)):=by
 obtain ⟨A,B,C,U⟩:=dims a ha
 have G2:Gamma 2=1:=by simpa using Gamma_nat_eq_factorial 1
 have G4:Gamma 4=6:=by convert (Gamma_nat_eq_factorial 3) using 1 <;>norm_num [Nat.factorial]
 have G:Gamma a=(a-1)*Gamma (a-1):=by convert Gamma_add_one (show a-1≠0 by linarith) using 1 <;>congr 1 <;>ring
 have J:Gamma (a-1)=(a-2)*Gamma (a-2):=by convert Gamma_add_one (show a-2≠0 by linarith) using 1 <;>congr 1 <;>ring
 rw [contactCoefficient,A,B,C,U,show ((4:ℕ):ℝ)/2=2 by norm_num,rpow_two]
 change π^2/2*(Gamma a*Gamma (a-2)*Gamma 2*Gamma 2)/(Gamma a*Gamma a*Gamma 4)=_
 rw [G2,G4,G,J]
 field_simp [show a-1≠0 by linarith,show a-2≠0 by linarith,(Gamma_pos_of_pos (show 0<a-2 by linarith)).ne'] <;>ring

def resp(L a:ℝ):ℝ:=L^3*(2*a-4)*boundaryC a
theorem actual_source_norm{L a:ℝ}(hL:0<L)(ha:2<a){x y:E4}(hxy:x≠y):
 Tendsto (fun z=>L^3*flux a z (dist x y^2)) (𝓝[>] 0) (𝓝 (resp L a/(dist x y)^(2*a))):=by
 have H:=(separated_two_point ha hxy).const_mul (L^3)
 convert H using 1
 unfold resp boundaryC;ring
def Cphys(L a g:ℝ):ℝ:=g*L^2/(4*π^2*(a-2))
/-- Two unit A external operators (their norm square is resp),
 third leg is raw marginal coupling coordinate, NOT rescaled operator. -/
theorem actual_positions{L a:ℝ}(hL:0<L)(ha:2<a)(g:ℝ){x y w:E4}(hxy:x≠y)(hyw:y≠w)(hxw:x≠w):
 L^5*(∫Z,D5 (massData a ha) g x y w Z ∂halfSpace 4)/resp L a=
 Cphys L a g*angularShape (massData a ha) x y w:=by
 obtain ⟨A,B,C,U⟩:=dims a ha
 rw [(normalized_three (d:=massData a ha) (by rw [A];exact ha) (by rw [B];exact ha) (by rw [C];norm_num) g hxy hyw hxw).2,A,B,C,actual_mass_contact]
 unfold resp Cphys boundaryC
 norm_num
 field_simp [hL.ne',pi_ne_zero,show a-1≠0 by linarith,show a-2≠0 by linarith,show 2*a-4≠0 by linarith,show -4+a*2≠0 by linarith] <;>ring_nf
 field_simp [show -4+a*2≠0 by linarith] <;>ring

def massSq(L:ℝ)(Δ:ℝ→ℝ)(lam:ℝ):ℝ:=Δ lam*(Δ lam-4)/L^2
def vertex(L:ℝ)(Δ:ℝ→ℝ)(lam:ℝ):ℝ:=lam*deriv (massSq L Δ) lam
lemma massJet{L lam D:ℝ}{Δ:ℝ→ℝ}(G:HasDerivAt Δ D lam):
 HasDerivAt (massSq L Δ) (2*(Δ lam-2)*D/L^2) lam:=by
 convert (G.mul (G.sub_const 4)).div_const (L^2) using 1
 · rfl
 · ring
lemma true_log_coupling_vertex{L lam D:ℝ}{Δ:ℝ→ℝ}(hlam:0<lam)(G:HasDerivAt Δ D lam)(A:ℝ):
 HasDerivAt (fun φ=>massSq L Δ (exp φ)*A^2/2) (vertex L Δ lam*A^2/2) (log lam):=by
 have M:HasDerivAt (massSq L Δ) (2*(Δ lam-2)*D/L^2) (exp (log lam)):=by rw [exp_log hlam];exact massJet G
 have F:=((M.comp (log lam) (hasDerivAt_exp (log lam))).mul_const (A^2)).div_const 2
 rw [exp_log hlam] at F
 unfold vertex;rw [(massJet (L:=L) G).deriv]
 convert F using 1 <;> first | rfl | (funext x; change massSq L Δ (exp x) * A^2 / 2 = (massSq L Δ (exp x)) * A^2 / 2; rfl) | ring
theorem absolute_slope{L lam D:ℝ}{Δ:ℝ→ℝ}(hL:0<L)(ha:2<Δ lam)(G:HasDerivAt Δ D lam):
 Cphys L (Δ lam) (vertex L Δ lam)=lam*D/(2*π^2):=by
 rw [Cphys,vertex,(massJet (L:=L) G).deriv]
 field_simp [hL.ne',pi_ne_zero,show Δ lam-2≠0 by linarith] <;>ring
/-- Existing true CFT Kelvin annulus theorem convention inserts
 minus ∂S, hence negative of Cphys. Its arbitrary smooth offset
 is kept. Ward condition means physical log variation after contacts. -/
theorem independent_ward_match{L lam D O:ℝ}{Δ offset:ℝ→ℝ}(hL:0<L)(ha:2<Δ lam)(G:HasDerivAt Δ D lam)(J:HasDerivAt offset O lam){x y:E4}(hxy:y≠x):
 Tendsto (wardError x y offset Δ lam (-Cphys L (Δ lam) (vertex L Δ lam))) atTop (𝓝 0):=by
 apply (marginal_diagonal_iff (C:=-Cphys L (Δ lam) (vertex L Δ lam)) hxy J G).2
 rw [absolute_slope hL ha G];ring
def dilatonResponse(L N:ℝ):ℝ:=N^2/(8*π^2*L^3)*resp L 4
lemma raw_dilaton_norm{L N:ℝ}(hL:0<L):dilatonResponse L N=3*N^2/π^4:=by
 unfold dilatonResponse resp boundaryC
 norm_num;field_simp [hL.ne',pi_ne_zero] <;>ring
theorem unit_dilaton_square{L lam D N:ℝ}{Δ:ℝ→ℝ}(hL:0<L)(hN:0<N)(ha:2<Δ lam)(G:HasDerivAt Δ D lam):
 (Cphys L (Δ lam) (vertex L Δ lam)/sqrt (dilatonResponse L N))^2=(lam*D)^2/(12*N^2):=by
 rw [absolute_slope hL ha G,div_pow,raw_dilaton_norm hL,sq_sqrt (by positivity)]
 field_simp [hN.ne',pi_ne_zero] <;>ring
#print axioms actual_mass_contact
#print axioms actual_source_norm
#print axioms actual_positions
#print axioms true_log_coupling_vertex
#print axioms independent_ward_match
#print axioms unit_dilaton_square
end AdS5CFT4.Protected.MarginalMassDerivative
