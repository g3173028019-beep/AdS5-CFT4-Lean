import AdS5CFT4.Gauge.BulkSoundHamiltonian

/-! # The physical stress Ward identities emerge at the normalizable boundary
Take H_ab=u² a_ab(u), H'_ab=u v_ab(u) with arbitrary convergent (not
assumed analytic) coefficients a→A, v→2A. The true radial Hamiltonian and
two momentum constraints imply the traceless and conserved four-dimensional
stress rows. In particular the master observable measures energy even at
nonzero k, except on the light cone. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex BulkSound Filter Set Ix
open scoped Topology
def scale (v:ℂ) (s:SJet):SJet:=⟨v*s.tt,v*s.tz,v*s.zz,v*s.aa⟩

def hBar (w q u:ℂ) (a v:SJet) := 3*f u*v.tt/2+(u^2-3)*(v.zz+v.aa)/2+
  u*(q^2*a.tt+2*q*w*a.tz/f u+w^2*a.zz/f u+(w^2-q^2*f u)*a.aa/f u)
def tBar (w q u:ℂ) (a v:SJet) := I*(q*v.tz/2+w*(v.zz+v.aa)/2+
  q*u^2*a.tz/f u+u^2*w*(a.zz+a.aa)/(2*f u))
def zBar (w q u:ℂ) (a v:SJet) := I*(q*v.tt/2+w*v.tz/(2*f u)-q*v.aa/2-q*u^2*a.tt/(2*f u))
theorem cutoff_rows {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (a v:SJet) :
    ham w q u (scale (u^2) a) (scale u v) =u^2*hBar w q u a v ∧
    constraint w q u (scale (u^2) a) (scale u v) t=u*tBar w q u a v ∧
    constraint w q u (scale (u^2) a) (scale u v) z=u*zBar w q u a v := by
  rw [ham_row hu hf,tr_row hu hf,zr_row hu hf]
  refine ⟨?_,?_,?_⟩ <;> simp [hBar,tBar,zBar,Ec,E0r,E1r,scale] <;> ring

abbrev UVPars:=ℝ × ((Fin 4→ℂ) × (Fin 4→ℂ))
theorem uv_ward {w q : ℂ} {a v : ℝ→Fin 4→ℂ} {A:SJet}
    (ha:Tendsto a (𝓝[>] 0) (𝓝 (components A))) (hv:Tendsto v (𝓝[>] 0) (𝓝 (components (scale 2 A))))
    (on : ∀ᶠ u : ℝ in 𝓝[>] 0,
      ham w q u (scale ((u:ℂ)^2) (pack (a u))) (scale u (pack (v u)))=0 ∧
      (∀i,constraint w q u (scale ((u:ℂ)^2) (pack (a u))) (scale u (pack (v u))) i=0)) :
    A.tt=A.zz+A.aa ∧ q*A.tz= -w*A.tt ∧ q*A.zz= -w*A.tz := by
  let F:ℝ→UVPars:=fun x=>(x,a x,v x)
  let p:UVPars := (0,components A,components (scale 2 A))
  have T : Tendsto F (𝓝[>] 0) (𝓝 p):=(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (ha.prodMk_nhds hv)
  let H0 (p:UVPars):=hBar w q p.1 (pack p.2.1) (pack p.2.2)
  let H1 (p:UVPars):=tBar w q p.1 (pack p.2.1) (pack p.2.2)
  let H2 (p:UVPars):=zBar w q p.1 (pack p.2.1) (pack p.2.2)
  have hc : ContinuousAt H0 p := by unfold H0 hBar f pack;fun_prop (disch:=norm_num [p])
  have tc : ContinuousAt H1 p := by unfold H1 tBar f pack;fun_prop (disch:=norm_num [p])
  have zc : ContinuousAt H2 p := by unfold H2 zBar f pack;fun_prop (disch:=norm_num [p])
  have block : ∀ᶠ x : ℝ in 𝓝[>] 0,H0 (F x)=0 ∧ H1 (F x)=0 ∧ H2 (F x)=0 := by
    filter_upwards [on,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with s eq pos hi
    change 0<s at pos;change s<1 at hi
    have h0 : (s:ℂ)≠0:=ofReal_ne_zero.mpr pos.ne'
    have hf : f (s:ℂ)≠0 := by unfold f;exact_mod_cast (show 1-s^2≠0 by nlinarith [mul_pos (sub_pos.mpr hi) (show 0<1+s by linarith)])
    obtain ⟨e0,e1,e2⟩:=cutoff_rows h0 hf w q (pack (a s)) (pack (v s))
    rw [eq.1] at e0;rw [eq.2 t] at e1;rw [eq.2 z] at e2
    exact ⟨(mul_eq_zero.mp e0.symm).resolve_left (pow_ne_zero _ h0),(mul_eq_zero.mp e1.symm).resolve_left h0,(mul_eq_zero.mp e2.symm).resolve_left h0⟩
  have get {f:UVPars→ℂ} (C:ContinuousAt f p) (Z:∀ᶠ x in 𝓝[>] (0:ℝ),f (F x)=0) : f p=0 :=
    tendsto_nhds_unique (C.tendsto.comp T) (tendsto_const_nhds.congr' (Z.mono fun _ h=>h.symm))
  have h0:=get hc (block.mono fun _ h=>h.1)
  have h1:=get tc (block.mono fun _ h=>h.2.1)
  have h2:=get zc (block.mono fun _ h=>h.2.2)
  norm_num [H0,H1,H2,p,components,pack,scale,hBar,tBar,zBar,f] at h0 h1 h2
  have tr:A.tt=A.zz+A.aa:=by linear_combination h0/3
  exact ⟨tr,by linear_combination h1+w*tr,by linear_combination h2-q*tr⟩

theorem energy_projection {q:ℂ} (nq:q≠0) (c:ℂ) (A:SJet) (tr:A.tt=A.zz+A.aa)
    (tt:q*A.tz= -(c*q)*A.tt) (zz:q*A.zz= -(c*q)*A.tz) :
    Z (c*q) q 0 A=3*q^2*(1-c^2)^2*A.tt := by
  have m:A.tz= -c*A.tt := (mul_right_inj' nq).mp (by linear_combination tt)
  have z:A.zz=c^2*A.tt := (mul_right_inj' nq).mp (by linear_combination zz-c*tt)
  unfold Z soundZ f;rw [m,z,show A.aa=A.tt-c^2*A.tt by linear_combination -tr - z];ring

#print axioms uv_ward
#print axioms energy_projection
end AdS5CFT4.Gauge.BulkSound.Raw
