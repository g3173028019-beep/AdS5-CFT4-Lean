import AdS5CFT4.Protected.ExtremalSurfaceCurrent

/-! # The short boundary sources carry no extremal surface atom
Although both short factors blow up at their own insertion, the sliced
current has order z^(2q-4) there. This stays bounded also at the
Breitenlohner–Freedman value q=2. Away from the three points it decays.
These estimates use the exact unregulated integrand, before integration. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real Filter MeasureTheory Set Witten Witten.Contact
open scoped Topology
def bracket (q r z:ℝ) (x y w X:E4):ℝ:=
 2*(q+r)*frac z X w-2*r*frac z X x-2*q*frac z X y
def pref (q r z:ℝ) (x y w X:E4):ℝ:=
 z^(2*(q+r)-4)*short r z X x*short q z X y*short (q+r) z X w
lemma exact_pref (q r:ℝ) {z:ℝ} (hz:0<z) (x y w X:E4):
 current q r z x y w X=pref q r z x y w X*bracket q r z x y w X:=by
 have e:z^(2*(q+r)-4)=z^r*z^q*z^(q+r)*(z^4)⁻¹:=by
   rw [rpow_sub hz,show 2*(q+r)=r+q+(q+r) by ring,rpow_add hz (r+q),rpow_add hz r];norm_num;ring
 rw [basic _ _ hz];congr 1
 unfold pref bulk genK short;rw [e];ring
private lemma flux_triangle {q r a b c:ℝ} (hq:0≤q) (hr:0≤r)
 (ha:0≤a ∧ a≤1) (hb:0≤b ∧ b≤1) (hc:0≤c ∧ c≤1):
 |2*(q+r)*a-2*r*b-2*q*c|≤4*(q+r):=by
 have e (n v:ℝ) (hn:0≤n) (h:0≤v ∧ v≤1):0≤2*n*v ∧ 2*n*v≤2*n:=
  ⟨mul_nonneg (by positivity) h.1,mul_le_of_le_one_right (by positivity) h.2⟩
 obtain ⟨a0,a1⟩:=e (q+r) a (add_nonneg hq hr) ha
 obtain ⟨b0,b1⟩:=e r b hr hb;obtain ⟨c0,c1⟩:=e q c hq hc
 rw [abs_le];constructor <;> linarith
lemma bracket_bound {q r z:ℝ} (hq:0≤q) (hr:0≤r) (hz:0<z) (x y w X:E4):
 |bracket q r z x y w X|≤4*(q+r):=
 flux_triangle hq hr (frac_range hz X w) (frac_range hz X x) (frac_range hz X y)
lemma geom_bound {s z e:ℝ} (hs:0≤s) (he:0<e) (X a:E4) (hh:e≤dist X a^2+z^2):
 short s z X a≤e^(-s):=rpow_le_rpow_of_nonpos he hh (neg_nonpos.mpr hs)
lemma short_pos (s:ℝ) {z:ℝ} (hz:0<z) (X a:E4):0<short s z X a:=by unfold short;positivity
lemma pref_pos (q r:ℝ) {z:ℝ} (hz:0<z) (x y w X:E4):0<pref q r z x y w X:=by
 unfold pref;exact mul_pos (mul_pos (mul_pos (rpow_pos_of_pos hz _) (short_pos _ hz ..)) (short_pos _ hz ..)) (short_pos _ hz ..)
lemma current_measurable (q r:ℝ) {z:ℝ} (hz:0<z) (x y w:E4):Measurable (current q r z x y w):=by
 simp_rw [show current q r z x y w=fun X=>pref q r z x y w X*bracket q r z x y w X by funext X;exact exact_pref q r hz ..]
 unfold pref short bracket frac;fun_prop
lemma near_short {q r z e:ℝ} (hq:2≤q) (hr:0≤r) (hz:0<z) (hz1:z≤1) (he:0<e)
 (x y w X:E4) (hy:e≤dist X y^2) (hw:e≤dist X w^2):
 |current q r z x y w X|≤e^(-q)*e^(-(q+r))*(4*(q+r)):=by
 have hq':0≤q:=by linarith
 have hd:e≤dist X y^2+z^2:=by linarith [sq_nonneg z]
 have hw':e≤dist X w^2+z^2:=by linarith [sq_nonneg z]
 have a:short r z X x≤z^(-2*r):=by
   have b:=geom_bound hr (sq_pos_of_pos hz) X x (by linarith [sq_nonneg (dist X x)]:z^2≤dist X x^2+z^2)
   rw [←rpow_two z,←rpow_mul hz.le,show 2*(-r) = -2*r by ring] at b;exact b
 have b:=geom_bound hq' he X y hd
 have c:=geom_bound (add_nonneg hq' hr) he X w hw'
 have d:z^(2*(q+r)-4)*z^(-2*r)≤1:=by
   rw [←rpow_add hz,show 2*(q+r)-4+-2*r=2*q-4 by ring]
   exact rpow_le_one hz.le hz1 (by linarith)
 have P:pref q r z x y w X≤e^(-q)*e^(-(q+r)):=by
   unfold pref
   calc
     _≤z^(2*(q+r)-4)*z^(-2*r)*e^(-q)*e^(-(q+r)):=by
       exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a (rpow_nonneg hz.le _)) b (short_pos q hz ..).le (by positivity)) c (short_pos _ hz ..).le (by positivity)
     _≤1*e^(-q)*e^(-(q+r)):=by gcongr
     _=_:=by ring
 rw [exact_pref _ _ hz,abs_mul,abs_of_pos (pref_pos _ _ hz ..)]
 exact mul_le_mul P (bracket_bound hq' hr hz ..) (abs_nonneg _) (by positivity)
lemma swap_short (q r:ℝ) {z:ℝ} (hz:0<z) (x y w X:E4):
 current q r z x y w X=current r q z y x w X:=by
 rw [exact_pref _ _ hz,exact_pref _ _ hz];unfold pref bracket;rw [add_comm r q];ring
lemma point_decay {q r:ℝ} (hm:0<2*(q+r)-4) (x y w X:E4) (hx:X≠x) (hy:X≠y) (hw:X≠w):
 Tendsto (fun z=>current q r z x y w X) (𝓝[>] 0) (𝓝 0):=by
 have ds (k:ℝ) (a:E4) (ha:X≠a):ContinuousAt (fun z:ℝ=>short k z X a) 0:=by
   unfold short;fun_prop (disch:=simp [ha])
 have df (a:E4) (ha:X≠a):ContinuousAt (fun z:ℝ=>frac z X a) 0:=by
   unfold frac;fun_prop (disch:=simp [ha])
 have d:ContinuousAt (fun z=>pref q r z x y w X*bracket q r z x y w X) 0:=by
   unfold pref bracket
   exact (((((continuousAt_rpow_const 0 _ (.inr hm.le)).mul (ds r x hx)).mul (ds q y hy)).mul
     (ds (q+r) w hw)).mul (((continuousAt_const.mul (df w hw)).sub (continuousAt_const.mul (df x hx))).sub (continuousAt_const.mul (df y hy))))
 have lim:=d.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 simp [pref,zero_rpow hm.ne'] at lim
 apply lim.congr';filter_upwards [self_mem_nhdsWithin] with z hz using (exact_pref q r hz x y w X).symm
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.near_short
