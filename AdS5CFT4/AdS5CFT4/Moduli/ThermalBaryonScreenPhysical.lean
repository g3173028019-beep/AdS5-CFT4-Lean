import AdS5CFT4.Moduli.ThermalBaryonScreenMaximum
/-! The compact maximizer is a genuinely admissible finite bulk
vertex, not just a maximum of an auxiliary extrapolation. Explicit
inverse r=H/(1-t²)^(1/4) maps every interior point to actual
parameters and force-balanced string. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalBaryon
open Real Set ThermalSchwinger

theorem physical_from_t {L H T a t:ℝ}(Lp:0<L)(Hp:0<H)(Tp:0<T)
    (a0:5/8<a)(U:t∈Ioo (minRedshift a) 1):
    ∃P:Params,P.L=L ∧ P.H=H ∧ P.T=T ∧
      sqrt (1-ratio P P.R)=t ∧ ratio P P.R≤maxRatio a:=by
  have U':t∈Icc (minRedshift a) 1:=⟨U.1.le,U.2.le⟩
  have tp:=t_pos U'
  have Z:=z_range U'
  have zp:0<branchZ t:=by unfold branchZ;nlinarith [mul_pos (sub_pos.mpr U.2) (show 0<1+t by positivity)]
  let s:=sqrt (sqrt (branchZ t))
  have sp:0<s:=sqrt_pos.mpr (sqrt_pos.mpr zp)
  have S:s<1:=by
    have A:sqrt (branchZ t)<1:=by simpa using sqrt_lt_sqrt zp.le Z.2
    simpa [s] using sqrt_lt_sqrt (sqrt_nonneg _) A
  let R:=H/s
  have HR:H<R:=by rw [lt_div_iff₀ sp];nlinarith [mul_pos Hp (sub_pos.mpr S)]
  let P:Params:=⟨L,T,H,R,Lp,Tp,Hp,HR⟩
  have E:ratio P P.R=branchZ t:=by
    unfold ratio
    change H^4/R^4=branchZ t
    unfold R
    have s4:s^4=branchZ t:=by
      change (sqrt (sqrt (branchZ t)))^4=branchZ t
      rw [show ∀x:ℝ,x^4=(x^2)^2 by intro x;ring,sq_sqrt (sqrt_nonneg _),sq_sqrt zp.le]
    field_simp [Hp.ne',sp.ne']
    nlinarith
  refine ⟨P,rfl,rfl,rfl,?_,?_⟩
  · rw [E];unfold branchZ;rw [sub_sub_cancel,sqrt_sq tp.le]
  · rw [E];unfold branchZ maxRatio
    nlinarith [mul_nonneg (sub_nonneg.mpr U.1.le) (show 0≤t+minRedshift a by positivity [min_redshift_pos a])]

theorem genuine_maximizer {L H T a:ℝ}(Lp:0<L)(Hp:0<H)(Tp:0<T)(a0:5/8<a)(a1:a≤1):
    ∃P:Params,P.L=L ∧ P.H=H ∧ P.T=T ∧ ratio P P.R≤maxRatio a ∧
      0<boundaryRadius P (branchGamma a (sqrt (1-ratio P P.R))) ∧
      ∀Q:Params,Q.L=L→Q.H=H→Q.T=T→ratio Q Q.R≤maxRatio a→
        boundaryRadius Q (branchGamma a (sqrt (1-ratio Q Q.R)))≤
          boundaryRadius P (branchGamma a (sqrt (1-ratio P P.R))) :=by
  obtain ⟨t,U,pos,maximal⟩:=classical_maximum Lp Hp a0 a1
  obtain ⟨P,PL,PH,PT,E,B⟩:=physical_from_t Lp Hp Tp a0 U
  have X:boundaryRadius P (branchGamma a (sqrt (1-ratio P P.R)))=scaledRadius L H a t:=by
    rw [actual_selected_radius P a0 a1 B,PL,PH,E]
  refine ⟨P,PL,PH,PT,B,by rw [X];exact pos,?_⟩
  intro Q QL QH QT BQ
  rw [actual_selected_radius Q a0 a1 BQ,QL,QH,X]
  exact maximal _ (actual_t_map Q a0 BQ).1

#print axioms physical_from_t
#print axioms genuine_maximizer
end AdS5CFT4.Moduli.ThermalBaryon
