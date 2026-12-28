import AdS5CFT4.SUSY.RChannelTreePoleNormalize

/-! Genuine unequal-external 2233 first direct-channel pole.
The independent bulk source is n=1 (p=3), hence b=a+1,
with actual pairwise unequal external normalization and
Gamma(a) Gamma (a+1) rather than Gamma(a)^2. Only the exchange
inside equal external pairs, σ↔τ and c↔d, is a symmetry
on the same amplitude; crossing 13 would change external order.
No p=2 physical amplitude is substituted for this p=3 source. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.RChannel
open AdS5CFT4.Protected.MixedQuartic
open AdS5CFT4.Protected.Witten.MixedExchange (charge)
open Real

def clearMono(a c d:ℝ):Fin 6→ℝ:=
 ![c*d,
  -d^2*(d+1)/(1-c)-c*d-(1-a)*(a+1)*d/(1-c),
  -c^2*(c+1)/(1-d)-c*d-(1-a)*(a+1)*c/(1-d),
  (1-a)*(a+1)*d/(1-c),
  -(1-a)*((a+1)*d/(1-c)+(a+1)*c/(1-d)+a*(a+1)*(a+2)/((1-c)*(1-d))),
  (1-a)*(a+1)*c/(1-d)]
def clearRead(a c d:ℝ):Label→ℝ:=
 channelRead (clearMono a c d 0) (clearMono a c d 1) (clearMono a c d 2)
 (clearMono a c d 3) (clearMono a c d 4) (clearMono a c d 5)
def clearPoly(a c d s t:ℝ):ℝ:=
 clearMono a c d 0+clearMono a c d 1*s+clearMono a c d 2*t+
 clearMono a c d 3*s^2+clearMono a c d 4*s*t+clearMono a c d 5*t^2

lemma actual_mixed_clear {A:ℝ}(hA:0<A)(a c d s t:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 2*(1-a)*SourceBridge.fullSource A 1 a (a+1) c d s t=
 SourceBridge.scale A 3*clearPoly a c d s t:=by
 rw [SourceBridge.actual_full_source hA 1 _ _ _ _ _ _ ha hc hd]
 change 2*(1-a)*(SourceBridge.scale A 3*FullRational.bulk 3 a (a+1) c d s t)=_
 rw [FullRational.full_tree_identity 3 a (a+1) c d s t (by ring) hD
  (by norm_num) (by norm_num) (by norm_num) ha hc hd]
 unfold FullRational.ward clearPoly
 norm_num [clearMono]
 field_simp [sub_ne_zero.mpr ha.symm,sub_ne_zero.mpr hc.symm,sub_ne_zero.mpr hd.symm]
 ring

def actual2233(A a c d:ℝ):ℝ→ℝ→ℝ:= fun x y=>
 2*(1-a)*SourceBridge.fullSource A 1 a (a+1) c d (rs x y) (rt x y)

theorem mixed_expansion {A:ℝ}(hA:0<A)(a c d:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 actual2233 A a c d=
 finiteExpansion stressLabels (fun i=>SourceBridge.scale A 3*clearRead a c d i):=by
 funext x y
 unfold actual2233
 rw [actual_mixed_clear hA a c d _ _ hD ha hc hd]
 norm_num [clearPoly,finiteExpansion,stressLabels,clearRead,channelRead,
  realHarm00,realHarm10,realHarm11,realHarm20,realHarm21,realHarm22]
 ring

/-- Actual integral of the pole-cleared physical 2233 source
in every R channel at any regular off-pole Mellin point. -/
theorem actual_mixed_projected {A:ℝ}(hA:0<A)(a c d:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1)(i:I6):
 projection (lab i).1 (lab i).2 (actual2233 A a c d)=
 SourceBridge.scale A 3*clearRead a c d (lab i):=by
 rw [mixed_expansion hA a c d hD ha hc hd,
  actual_projection _ _ (by fin_cases i <;>decide) _ _ stress_labels_valid]
 fin_cases i <;>norm_num [lab,stressLabels]

def mixedResidue(A c:ℝ):I6→ℝ:=SourceBridge.scale A 3 •
 ![1/6-c*(1-c)/2,(2*c-1)/6,1/6,0,0,0]

/-- Independent p=3 cleared expression at a=1, c+d=1.
Nonzero channels match the spin 2,1,0 exchanges as before,
but with the unequal external absolute source normalization. -/
theorem mixed_residue_read(A c:ℝ)(hc0:c≠0)(hc1:c≠1):
 (fun i:I6=>SourceBridge.scale A 3*clearRead 1 c (1-c) (lab i))=mixedResidue A c:=by
 funext i
 fin_cases i <;>norm_num [clearRead,channelRead,clearMono,lab,mixedResidue,Pi.smul_apply,smul_eq_mul] <;>
  field_simp [hc0,sub_ne_zero.mpr hc1.symm] <;>ring <;>simp

theorem direct_mixed_swap(A c:ℝ):M12 *ᵥ mixedResidue A (1-c)=mixedResidue A c:=by
 funext i
 fin_cases i <;>norm_num [M12,mixedResidue,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Fin.sum_univ_succ] <;>ring <;>simp

/-- The unequal external measure must not be replaced
with the p=2 measure off the pole. At this direct s=2
pole the extra Gamma(2) is exactly one. -/
def mixedMeasure(a c d:ℝ):ℝ:=Gamma a*Gamma (a+1)*Gamma c^2*Gamma d^2
theorem mixed_measure_at_pole(c:ℝ):mixedMeasure 1 c (1-c)=Gamma c^2*Gamma (1-c)^2:=by
 unfold mixedMeasure
 norm_num [gamma_two]
theorem mixed_measure_swap(a c d:ℝ):mixedMeasure a c d=mixedMeasure a d c:=by
 unfold mixedMeasure;ring

theorem mixed_absolute_scale(N:ℕ)(hN:0<N):
 SourceBridge.scale (AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22.Quartic.actionPrefactor N) 3=
 12/(N:ℝ)^2:=by
 have E:=SourceBridge.absolute_scale N 1 hN
 have G:Gamma (3:ℝ)=2:=by rw [show (3:ℝ)=(2:ℕ)+1 by norm_num,Gamma_nat_eq_factorial];norm_num
 norm_num [charge,G] at E
 rw [E]
 ring

#print axioms actual_mixed_clear
#print axioms actual_mixed_projected
#print axioms mixed_residue_read
#print axioms direct_mixed_swap
#print axioms mixed_measure_at_pole
#print axioms mixed_absolute_scale
end AdS5CFT4.SUSY.RChannel
