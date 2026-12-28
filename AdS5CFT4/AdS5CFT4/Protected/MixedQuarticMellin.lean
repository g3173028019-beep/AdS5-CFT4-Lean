import AdS5CFT4.Protected.MixedQuarticContact
import AdS5CFT4.Protected.MixedEqualPairSpinMellin

/-! Real original full 22pp quartic contact transform. The four
external differentiations of the independently reduced two-tower
action are kept separately, as the tensor coefficients are not
arbitrarily equated. Every derivative mark is an actual L1 density.
The resulting full contact polynomial is affine in the six real
Mellin slots, not quadratic. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22.Quartic
open Real MeasureTheory Set Filter Mellin Finset
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.Graviton.MixedTensor (pval)
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead

def fullProfile(n:ℕ)(r:Coefficients)(v:Weights)(U V:ℝ):ℝ:=
 baseCoeff n r*(amplitudeScale v*profile v U V)+(marks n r).shapes v U V

theorem actual_contact_position(n:ℕ)(r:Coefficients){a b c e:E4}(h:separated a b c e):
 let s:=orderedSix h
 Integrable (full n r a b c e) (halfSpace 4) ∧
 (∫X,full n r a b c e X ∂halfSpace 4)=externalScale (w n) s*fullProfile n r (w n) s.crossU s.crossV:=by
 dsimp only
 have H:=(marks n r).position_sum (w n) h (base_L1 n h)
 have A:Integrable (fun X=>baseCoeff n r*density (w n) a b c e X) (halfSpace 4):=(base_L1 n h).const_mul _
 have E:∀ᵐ X:Point 4 ∂halfSpace 4, full n r a b c e X=
  baseCoeff n r*density (w n) a b c e X+(marks n r).bulks (w n) a b c e X:=
  Derivative.positive_height.mono (fun _ hz=>actual_full n r a b c e hz)
 constructor
 · exact (A.add H.1).congr (E.mono fun _ eq=>eq.symm)
 · rw [integral_congr_ae E,integral_add A H.1,integral_const_mul,H.2]
   change baseCoeff n r*Dfun (w n) a b c e+_ =_
   rw [actual_unequal_profile _ h (base_L1 n h)]
   unfold fullProfile;ring

def bareMark(b:RealStrip)(i:Edge):ℝ:=mellinConstant (raised b.w i)*delta b i
lemma mark_fullGamma(b:RealStrip)(i:Edge):gammaSix (rise b .ab)*Mixed.relSingle b i=gammaSix b*bareMark b i:=by
 rw [Mixed.actual_rel_single,actual_gamma_raised]
 unfold bareMark;field_simp [(delta_pos b .ab).ne']

def contactPoly(n:ℕ)(r:Coefficients)(b:RealStrip):ℝ:=
 baseCoeff n r*mellinConstant b.w +
 (-4*pval n)*(r.L00*bareMark b .be+r.L10*bareMark b .ae+r.L01*bareMark b .bc+r.L11*bareMark b .ac)

theorem actual_contact_transform(n:ℕ)(r:Coefficients)(b:RealStrip):
 Integrable (Mixed.weighted b (fullProfile n r b.w)) pairs ∧
 (∫uv,Mixed.weighted b (fullProfile n r b.w) uv ∂pairs)=gammaSix b*contactPoly n r b:=by
 have H:=(marks n r).transform_sum b
 have A:Integrable (fun uv=>baseCoeff n r*amplitudeScale b.w*Mixed.weighted b (profile b.w) uv) pairs:=
  (Mixed.weighted_profile_L1 b).const_mul _
 have E(uv:Pair):Mixed.weighted b (fullProfile n r b.w) uv=
  baseCoeff n r*amplitudeScale b.w*Mixed.weighted b (profile b.w) uv+Mixed.weighted b ((marks n r).shapes b.w) uv:=by
   unfold Mixed.weighted fullProfile;ring
 constructor
 · exact (A.add H.1).congr (Eventually.of_forall fun uv=>(E uv).symm)
 · simp_rw [E];rw [integral_add A H.1,integral_const_mul,H.2]
   change baseCoeff n r*amplitudeScale b.w*transform b+_=_
   rw [mul_assoc,actual_unequal_mellin_coefficient]
   unfold Combination.relative marks contactPoly
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Term.relative]
   have M(i:Edge):gammaSix (rise b .ab)*Mixed.relSingle b i=gammaSix b*bareMark b i:=mark_fullGamma b i
   linear_combination (-4*pval n)*(r.L00*M .be+r.L10*M .ae+r.L01*M .bc+r.L11*M .ac)

def physicalStrip(q:Strip):RealStrip:=rise (base q) .ab
lemma physical_w(n:ℕ)(q:Strip)(hp:q.p=pval n):(physicalStrip q).w=w n:=by
 unfold physicalStrip rise base w wN
 dsimp only
 congr

lemma mark_coeff_phys(q:Strip):
 mellinConstant (raised (physicalStrip q).w .be)=C0 q.p/2 ∧
 mellinConstant (raised (physicalStrip q).w .ae)=C0 q.p/2 ∧
 mellinConstant (raised (physicalStrip q).w .bc)=C0 q.p/2 ∧
 mellinConstant (raised (physicalStrip q).w .ac)=C0 q.p/2:=by
 have C:coeff 2 3 q.p (q.p+1)=C0 q.p/2:=by
  unfold coeff C0
  rw [show (2+3+q.p+(q.p+1)-4)/2=q.p+1 by ring,gamma2,gamma3]
  have H:=Gamma_pos_of_pos (show 0<q.p+1 by linarith [q.hp])
  have J:=Gamma_pos_of_pos (show 0<q.p by linarith [q.hp])
  field_simp [H.ne',J.ne']
 have D:=perm_coeff 2 3 q.p (q.p+1)
 have E:=perm_last 2 3 q.p (q.p+1)
 have F:=perm_coeff 2 3 (q.p+1) q.p
 simp only [Mixed.coeff_matches]
 unfold physicalStrip rise base raised lowered Edge.incA Edge.incB Edge.incC Edge.incE
 norm_num
 simp [C,←D,←E,←F]

def contactAmplitude(n:ℕ)(r:Coefficients)(q:Strip):ℝ:=
 C0 q.p*(baseCoeff n r-2*pval n*(r.L00*x q+r.L10*y q+r.L01*y q+r.L11*x q))
theorem actual_contact_polynomial(n:ℕ)(r:Coefficients)(q:Strip):
 contactPoly n r (physicalStrip q)=contactAmplitude n r q:=by
 have A:=(single_coeffs q).2.2.2.2
 obtain ⟨B,C,D,E⟩:=mark_coeff_phys q
 obtain ⟨AB,AC,AE,BC,BE,CE⟩:=physical_slots q
 unfold contactPoly contactAmplitude bareMark
 change baseCoeff n r*mellinConstant (raised (base q).w .ab)+_=_
 rw [A,B,C,D,E]
 unfold physicalStrip
 simp only [exact_marked_slot,Edge.mark]
 simp [AB,AC,AE,BC,BE,CE,x,y]
 ring
theorem measured_contact(n:ℕ)(r:Coefficients)(q:Strip)(hp:q.p=pval n):
 Integrable (Mixed.weighted (physicalStrip q) (fullProfile n r (w n))) pairs ∧
 (∫uv,Mixed.weighted (physicalStrip q) (fullProfile n r (w n)) uv ∂pairs)=gammaSix (physicalStrip q)*contactAmplitude n r q:=by
 rw [←physical_w n q hp]
 have H:=actual_contact_transform n r (physicalStrip q)
 exact ⟨H.1,by rw [H.2,actual_contact_polynomial]⟩
#print axioms actual_contact_position
#print axioms actual_contact_transform
#print axioms measured_contact
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22.Quartic
