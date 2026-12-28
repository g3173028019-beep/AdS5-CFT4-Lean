import AdS5CFT4.Gauge.BulkSoundBrownYork
import AdS5CFT4.Gauge.BulkSoundBoundaryPole

/-! # Polar energy response to a unit boundary metric lapse
A unit h_tt at the boundary sources Z by 2q². Its normalizable coefficient
instead reads 3q²(1-c²)² A_tt. The normalizable Brown–York stress is
(ε+p) A_tt. These three independently determined readouts fix the pole
part, irrespective of terms analytic in frequency in a subtraction scheme.
The ordinary response here is δT_tt/δh_tt (no extra factor of −2). -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex Filter Set
open AdS5CFT4.Moduli.Black
open scoped Topology

def unitLapse:SJet:=⟨1,0,0,0⟩
theorem source_overlap (w q:ℂ) : Z w q 0 unitLapse=2*q^2 := by simp [Z,soundZ,f,unitLapse]

def weight (h c :ℂ):=2*h/(3*(1-c^2)^2)
def stressPolePart (h c q:ℂ):=weight h c*finitePart c q

/-- Combine the literal normalizable metric Ward rows and the gravitational
source normalization. Independent of an overall Fourier sign convention. -/
theorem project_energy {w q c n h :ℂ} {A:SJet} (nq:q≠0) (wq:w=c*q) (cn:1-c^2≠0)
    (tr:A.tt=A.zz+A.aa) (tt:q*A.tz= -w*A.tt) (zz:q*A.zz= -w*A.tz)
    (normal:Z w q 0 A=Z w q 0 unitLapse*n) :
    h*A.tt=weight h c*n := by
  subst w;rw [source_overlap,energy_projection nq c A tr tt zz] at normal
  have m : 3*(1-c^2)^2*A.tt=2*n := (mul_right_inj' (pow_ne_zero 2 nq)).mp (by linear_combination normal)
  unfold weight;rw [div_mul_eq_mul_div];apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ cn))).mpr;linear_combination h*m

/-- Both gravitational sound poles survive the metric projection and arbitrary
analytic source contacts. The residue is in c=w/q; multiply by q for w. -/
theorem sound_energy_poles {b:ℂ} (hb:b^2=1/3) (h:ℂ) (H:h≠0) :
    ∃ c:ℂ→ℂ,c 0=b ∧ HasDerivAt c (-I/3) 0 ∧
    Tendsto (fun q=>weight h (c q)*poleR (q,c q)) (𝓝 0) (𝓝 (-h/(4*b))) ∧
    ∀ᶠ q in 𝓝 (0:ℂ),weight h (c q)*poleR (q,c q)≠0 ∧ ∀K:ℂ→ℂ,AnalyticAt ℂ K (c q) →
      MeromorphicAt (fun s=>stressPolePart h s q+K s) (c q) ∧
      Tendsto (fun s=>(s-c q)*(stressPolePart h s q+K s)) (𝓝[≠] c q) (𝓝 (weight h (c q)*poleR (q,c q))) := by
  obtain ⟨c,cb,cd,cr,ck⟩:=two_sound_poles hb
  have bne:b≠0:=by intro e;rw [e] at hb;norm_num at hb
  have cn:1-b^2≠0:=by rw [hb];norm_num
  have ac {s:ℂ} (n:1-s^2≠0):AnalyticAt ℂ (weight h) s:=by
    unfold weight;fun_prop (disch:=exact mul_ne_zero (by norm_num) (pow_ne_zero _ n))
  have t:Tendsto c (𝓝 0) (𝓝 b):=cb ▸ cd.continuousAt.tendsto
  have combined:=((ac cn).continuousAt.tendsto.comp t).mul cr
  have J:weight h b*(-1/(6*b))= -h/(4*b) := by unfold weight;rw [hb];field_simp [bne];ring
  rw [J] at combined
  have l:∀ᶠ q in 𝓝 (0:ℂ),1-(c q)^2≠0:=((tendsto_const_nhds (x:=(1:ℂ))).sub (t.pow 2)).eventually_ne cn
  refine ⟨c,cb,cd,combined,?_⟩
  filter_upwards [ck,l,combined.eventually_ne (div_ne_zero (neg_ne_zero.mpr H) (mul_ne_zero (by norm_num) bne))] with q P n pn
  refine ⟨pn,?_⟩;intro K AK
  have bK:=AK.continuousAt.continuousWithinAt (s:={c q}ᶜ)
  have d: Tendsto (fun s:ℂ=>s-c q) (𝓝[≠] c q) (𝓝 0):=by
    have t : Tendsto id (𝓝[≠] c q) (𝓝 (c q)):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [id_eq,sub_self] using t.sub (tendsto_const_nhds (x:=c q))
  have L:=((ac n).continuousAt.continuousWithinAt (s:={c q}ᶜ)).tendsto.mul P.2.2
  have M:=L.add (d.mul bK.tendsto)
  rw [zero_mul,add_zero] at M
  refine ⟨((ac n).meromorphicAt.mul P.2.1).add AK.meromorphicAt,M.congr' ?_⟩
  filter_upwards with s;unfold stressPolePart;ring

/-- Independently sourced ideal stress conservation. In this convention
Γ^z_tt=−ik h_tt/2, so a unit lapse contributes h/2 to the momentum row.
Its acoustic c-plane residue equals the true gravity pole residue above. -/
def idealEnergy (h c:ℂ):=h/(2*(1/3-c^2))
theorem ideal_forced {h c δe p:ℂ} (n:1/3-c^2≠0) (E:p=c*δe)
    (P: -c*p+δe/3=h/2) : δe=idealEnergy h c := by
  unfold idealEnergy;apply (eq_div_iff (mul_ne_zero (by norm_num) n)).mpr;linear_combination 2*P+2*c*E
theorem ideal_residue {b:ℂ} (hb:b^2=1/3) (h:ℂ) :
    Tendsto (fun c=>(c-b)*idealEnergy h c) (𝓝[≠] b) (𝓝 (-h/(4*b))) := by
  have bne:b≠0:=by intro e;rw [e] at hb;norm_num at hb
  have n:b+b≠0:=by simpa [←two_mul] using mul_ne_zero (by norm_num: (2:ℂ)≠0) bne
  have d:ContinuousAt (fun c:ℂ=> -h/(2*(c+b))) b:=by fun_prop (disch:=exact mul_ne_zero (by norm_num) n)
  have T:=d.continuousWithinAt (s:={b}ᶜ) |>.tendsto
  change Tendsto _ _ (𝓝 (-h/(2*(b+b)))) at T
  rw [show 2*(b+b)=4*b by ring] at T
  apply T.congr';filter_upwards [self_mem_nhdsWithin] with c hc
  change c≠b at hc
  have de:=sub_ne_zero.mpr hc
  unfold idealEnergy;rw [←hb,show b^2-c^2= -(c-b)*(c+b) by ring]
  field_simp [de]

#print axioms sound_energy_poles
#print axioms ideal_residue
end AdS5CFT4.Gauge.BulkSound.Raw
