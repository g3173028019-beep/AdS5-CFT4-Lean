import AdS5CFT4.Protected.GlobalScalarCubicExchangeSecondOrder
import AdS5CFT4.Protected.NormalizedWittenThree
/-! Independent actual Euclidean three-point contact coefficient
in the same labelled g A² B/2 convention (two A derivatives give
g). Q=2Δ−2 is strictly nonextremal and there are no BF external
legs. Canonical scalar metric supplies L³ in the kinetic source
response and L⁵ in the potential volume. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCubicExchange
open Real MeasureTheory Filter AdS5CFT4.Protected.Witten
open AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Moduli.Global (area3 unit3_area)
open AdS5CFT4.Protected.GlobalQuartic (normFactor actual_norm_factor)
open scoped Topology

def contactData(Δ:ℝ)(hΔ:3≤Δ):Data 4:=⟨1,Δ-1,Δ-1,by norm_num,by linarith,by linarith,by push_cast;linarith⟩

lemma contact_dims(Δ:ℝ)(hΔ:3≤Δ):
 (contactData Δ hΔ).a=Δ ∧ (contactData Δ hΔ).b=Δ ∧
 (contactData Δ hΔ).c=2*Δ-2 ∧ (contactData Δ hΔ).u=2*Δ-3:=by
 unfold contactData Data.a Data.b Data.c Data.u
 push_cast
 exact ⟨by ring,by ring,by ring,by ring⟩

theorem actual_contact_coefficient(Δ:ℝ)(hΔ:3≤Δ):
 contactCoefficient (contactData Δ hΔ)=π^2/(2*(2*Δ-3)*(Δ-1)^2):=by
 obtain ⟨A,B,C,U⟩:=contact_dims Δ hΔ
 rw [contactCoefficient,A,B,C,U]
 change π^((4:ℝ)/2)/2*(Gamma (2*Δ-3)*Gamma 1*Gamma (Δ-1)*Gamma (Δ-1))/
  (Gamma Δ*Gamma Δ*Gamma (2*Δ-2))=_
 have H:0<Δ-1:=by linarith
 have J:0<2*Δ-3:=by linarith
 rw [show (4:ℝ)/2=2 by norm_num,rpow_two,Gamma_one,
   show Gamma Δ=(Δ-1)*Gamma (Δ-1) by convert Gamma_add_one H.ne' using 1 <;>congr 1 <;>ring,
   show Gamma (2*Δ-2)=(2*Δ-3)*Gamma (2*Δ-3) by
     convert Gamma_add_one J.ne' using 1 <;>congr 1 <;>ring]
 field_simp [H.ne',J.ne',(Gamma_pos_of_pos H).ne',(Gamma_pos_of_pos J).ne'] <;>ring

theorem independent_bare_ratio(L Δ:ℝ)(hΔ:3≤Δ):
 area3.real Set.univ*bareOverlap L Δ hΔ 0=
 (Δ-1)*L^5*contactCoefficient (contactData Δ hΔ):=by
 rw [actual_ground_overlap L Δ hΔ,unit3_area,actual_contact_coefficient]
 field_simp [show 2*Δ-3≠0 by linarith,show 2*Δ-2≠0 by linarith,show Δ-1≠0 by linarith] <;>ring

def boundaryResponse(L d:ℝ):ℝ:=L^3*(2*d-4)*boundaryC d
def unitLeg(L d:ℝ):ℝ:=boundaryC d/sqrt (boundaryResponse L d)

lemma response_positive{L d:ℝ}(hL:0<L)(hd:2<d):0<boundaryResponse L d:=by
 unfold boundaryResponse boundaryC
 positivity [show 0<d-1 by linarith,show 0<d-2 by linarith,show 0<2*d-4 by linarith]

theorem actual_scaled_response{L d:ℝ}(hL:0<L)(hd:2<d){x y:E4}(hxy:x≠y):
 Tendsto (fun z=>L^3*flux d z (dist x y^2)) (𝓝[>] 0)
  (𝓝 (boundaryResponse L d/(dist x y)^(2*d))) :=by
 have H:=(separated_two_point hd hxy).const_mul (L^3)
 convert H using 1
 unfold boundaryResponse boundaryC
 ring

theorem actual_unit_leg{L d:ℝ}(hL:0<L)(hd:2<d):
 unitLeg L d=sqrt (normFactor L d):=by
 have A:0<unitLeg L d:=by
   unfold unitLeg
   exact div_pos (by unfold boundaryC;positivity [show 0<d-1 by linarith,show 0<d-2 by linarith])
    (sqrt_pos.mpr (response_positive hL hd))
 have B:0<normFactor L d:=by
   rw [actual_norm_factor hL (by linarith:2≤d)]
   positivity [show 0<d-1 by linarith]
 have J:unitLeg L d^2=normFactor L d:=by
   unfold unitLeg
   rw [div_pow,sq_sqrt (response_positive hL hd).le,actual_norm_factor hL (by linarith:2≤d)]
   unfold boundaryResponse boundaryC
   field_simp [pi_ne_zero,hL.ne',show d-1≠0 by linarith,show d-2≠0 by linarith,show 2*d-4≠0 by linarith,show -4+d*2≠0 by linarith]
   ring_nf <;> field_simp [show -4+d*2≠0 by linarith] <;>ring
 have S:unitLeg L d^2=(sqrt (normFactor L d))^2:=by rw [J,sq_sqrt B.le]
 rcases (sq_eq_sq_iff_eq_or_eq_neg.mp S) with H|H
 · exact H
 · have T:=sqrt_nonneg (normFactor L d)
   linarith

def unitC(L Δ:ℝ)(hΔ:3≤Δ)(g:ℝ):ℝ:=
 g*L^5*contactCoefficient (contactData Δ hΔ)*(unitLeg L Δ)^2*unitLeg L (2*Δ-2)

theorem actual_unit_three_positions{L Δ:ℝ}(hL:0<L)(hΔ:3≤Δ)(g:ℝ)
 {x y w:E4}(hxy:x≠y)(hyw:y≠w)(hxw:x≠w):
 (L^5*(∫Z,D5 (contactData Δ hΔ) g x y w Z ∂halfSpace 4))/
  ((sqrt (boundaryResponse L Δ))^2*sqrt (boundaryResponse L (2*Δ-2)))=
 unitC L Δ hΔ g*angularShape (contactData Δ hΔ) x y w:=by
 obtain ⟨A,B,C,U⟩:=contact_dims Δ hΔ
 rw [(normalized_three (d:=contactData Δ hΔ) (by rw [A];linarith)
   (by rw [B];linarith) (by rw [C];linarith) g hxy hyw hxw).2,A,B,C]
 unfold unitC unitLeg
 ring

theorem canonical_global_vertex_ratio{L Δ:ℝ}(hL:0<L)(hΔ:3≤Δ)(g:ℝ):
 g*normOverlap L Δ hΔ 0=(Δ-1)*unitC L Δ hΔ g:=by
 unfold normOverlap unitC
 rw [actual_unit_leg hL (by linarith:2<Δ),actual_unit_leg hL (by linarith:2<2*Δ-2)]
 have E:0<normFactor L Δ:=by
  rw [actual_norm_factor hL (by linarith:2≤Δ)]
  positivity [show 0<Δ-1 by linarith]
 rw [sq_sqrt E.le,show recFactor L Δ 0=normFactor L (2*Δ-2) by rfl]
 calc _=g*(area3.real Set.univ*bareOverlap L Δ hΔ 0)*normFactor L Δ*sqrt (normFactor L (2*Δ-2)):=by ring
   _=_:=by rw [independent_bare_ratio];ring

theorem actual_selected_OPE_square{L Δ:ℝ}(hL:0<L)(hΔ:3≤Δ)(g:ℝ):
 selectedSecondOrder L Δ hΔ g=(Δ-1)^2*(unitC L Δ hΔ g)^2/4:=by
 calc
  _=(g*normOverlap L Δ hΔ 0)^2/4:=by
   rw [actual_selected_second_order hL hΔ,mul_pow,normOverlap_sq_ground hL hΔ]
   field_simp [pi_ne_zero,show 2*Δ-3≠0 by linarith] <;>ring
  _=_:=by rw [canonical_global_vertex_ratio hL hΔ];ring

theorem actual_selected_334_OPE_square{L:ℝ}(hL:0<L)(g:ℝ):
 selectedSecondOrder L 3 (by norm_num) g=(unitC L 3 (by norm_num) g)^2:=by
 rw [actual_selected_OPE_square hL]
 norm_num

#print axioms actual_contact_coefficient
#print axioms actual_unit_three_positions
#print axioms actual_selected_OPE_square
end AdS5CFT4.Protected.GlobalCubicExchange
