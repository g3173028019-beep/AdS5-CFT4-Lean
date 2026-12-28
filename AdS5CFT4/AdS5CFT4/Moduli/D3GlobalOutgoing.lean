import AdS5CFT4.Moduli.D3OutgoingUniqueness

/-! Coherent global half-line branch from restrictions of the
normalized transport. In particular, the point where the D3 equation
is inverted may recede with frequency: it is not fixed at a
prescribed radial cutoff. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Outer
open Complex Real Set Filter
open scoped Topology
theorem rescaleG {U R:ℝ}(hu:0<U)(hr:0<R)(a t:ℝ)(v:V2):
    (U/R) • G a R (U/R*t) v=G a U t v :=by
  have eq:R*(U/R*t)=U*t:=by field_simp
  have qeq:(U/R)*Q a R (U/R*t)=Q a U t:=by simp [Q,eq];field_simp
  ext <;> simp only [G,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,eq,←qeq,Complex.ofReal_mul] <;> ring
def shorter {a U R:ℝ}(hu:0<U)(hr:0<R)(le:U≤R)(D:IVP a R):IVP a U where
  u:=fun t↦D.u (U/R*t)
  ct:=by
    apply D.ct.comp (by fun_prop : ContinuousOn (fun t:ℝ↦U/R*t) (Icc 0 1))
    intro t ht
    exact ⟨mul_nonneg (div_pos hu hr).le ht.1,
      (mul_le_mul_of_nonneg_right ((div_le_one hr).mpr le) ht.1).trans (by simpa using ht.2)⟩
  zero:=by simpa using D.zero
  jet:=by
    intro t h
    have e:U/R*t<1 :=(mul_le_mul_of_nonneg_right ((div_le_one hr).mpr le) h.1.le).trans_lt (by simpa using h.2)
    have c:HasDerivAt (fun t:ℝ↦(U/R)*t) (U/R) t:=by simpa using (hasDerivAt_id t).const_mul (U/R)
    have p:=(D.jet _ ⟨mul_pos (div_pos hu hr) h.1,e⟩).scomp t c
    simpa only [Function.comp_def,rescaleG hu hr] using p

theorem natural_agree {a U R s:ℝ}(hu:0<U)(hr:0<R)(le:U≤R)(h0:0≤s)(h:s≤U):
    (natural a U hu).u (s/U)=(natural a R hr).u (s/R) :=by
  have z:=ivp_unique hu (natural a U hu) (shorter hu hr le (natural a R hr))
    (s:=s/U) ⟨div_nonneg h0 hu.le,(div_le_one hu).mpr h⟩
  change _ = (natural a R hr).u (U/R*(s/U)) at z
  simpa only [show U/R*(s/U)=s/R by field_simp] using z

def full(a s:ℝ):V2:=(natural a (|s|+2) (by positivity)).u (s/(|s|+2))
theorem read_at {a R s:ℝ}(hr:0<R)(h:0≤s)(le:s≤R):
    full a s=(natural a R hr).u (s/R) :=by
  unfold full;have pos : 0 < |s|+2:=by positivity
  have big : s ≤ |s|+2:=by linarith [le_abs_self s]
  rcases le_total (|s|+2) R with p|p
  · exact natural_agree pos hr p h big
  · exact (natural_agree hr pos p h le).symm

theorem full_zero(a:ℝ):full a 0=incomingData:=by
  rw [read_at (R:=1) (by norm_num) le_rfl (by norm_num),zero_div];exact (natural a 1 (by norm_num)).zero
theorem full_jet(a:ℝ){s:ℝ}(hs:0<s):HasDerivAt (full a) (G a 1 s (full a s)) s:=by
  let R:=s+2
  have hr:s<R:=by dsimp [R];linarith
  have rp:0<R:=hs.trans hr
  let D:=natural a R rp
  have j:=D.jet (s/R) ⟨div_pos hs rp,(div_lt_one rp).mpr hr⟩
  have d:HasDerivAt (fun t:ℝ↦(1/R)*t) (1/R) s:=by simpa using (hasDerivAt_id s).const_mul (1/R)
  have is:s/R=1/R*s:=by ring
  rw [is] at j
  have w:=j.scomp s d
  have rd:full a s=D.u (1/R*s):=by rw [←is];exact read_at rp hs.le hr.le
  rw [rd]
  have slope:(1/R) • G a R (1/R*s) (D.u (1/R*s))=G a 1 s (D.u (1/R*s)):=rescaleG (by norm_num) rp _ _ _
  rw [←slope]
  apply w.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs hr] with t ht
  change full a t=D.u (1/R*t)
  rw [show (1/R)*t=t/R by ring];exact read_at rp ht.1.le ht.2.le

#print axioms full_jet
end AdS5CFT4.Moduli.Absorb.Outer
