import AdS5CFT4.Localization.CircleImageAverage
noncomputable section
open Real MeasureTheory
open scoped Interval
namespace AdS5CFT4.Moduli.D3D4PeriodicQuartic
open AdS5CFT4.Localization.CircleImageKernel AdS5CFT4.Localization.CircleImageAverage

def ls(α:ℝ):ℝ:=2*π*α
def Lt(R:ℝ):ℝ:=2*π*R
def Ld(α R:ℝ):ℝ:=2*π*α/R
def gsDual(gs α R:ℝ):ℝ:=gs*sqrt α/R
def T3(gs α:ℝ):ℝ:=1/((2*π)^3*gs*α^2)
def T4(gs α:ℝ):ℝ:=1/((2*π)^4*gs*α^2*sqrt α)
def C3(gs α N:ℝ):ℝ:=4*π*gs*α^2*N
def C4(gs α N:ℝ):ℝ:=π*gs*α*sqrt α*N

def windingSq(α R r z:ℝ)(n:ℤ):ℝ:=(r^2+(z+Lt R*(n:ℝ))^2)/(ls α)^2

theorem actual_Wilson_mass {α R:ℝ}(A:0<α)(R0:0<R)(r z:ℝ)(n:ℤ):
    windingSq α R r z n=(r/ls α)^2+((2*π*(n:ℝ)+z/R)/Ld α R)^2:=by
  unfold windingSq ls Lt Ld
  field_simp [A.ne',R0.ne',pi_ne_zero] <;>ring

theorem kernel_two_int:(∫x:ℝ,unit 2 x)=π/2:=by
  have H:=integral_recurrence (show 1≤(1:ℝ) by norm_num)
  rw [integer_base] at H
  norm_num at H ⊢
  rw [H];ring

theorem actual_term {α r:ℝ}(A:0<α)(r0:0<r)(R z:ℝ)(n:ℤ):
    1/(windingSq α R r z n)^2=(ls α)^4*kernel 2 r (z+Lt R*(n:ℝ)):=by
  unfold windingSq kernel ls
  have B:0<r^2+(z+Lt R*(n:ℝ))^2:=by positivity
  rw [Real.rpow_neg B.le,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp [A.ne',pi_ne_zero,B.ne'] <;>ring

def weak(α R r z N:ℝ):ℝ:=N/(16*π^2)*∑'n:ℤ,1/(windingSq α R r z n)^2
def warp(gs α R r z N:ℝ):ℝ:=C3 gs α N*physical 2 r (Lt R) z
def strong(gs α R r z N:ℝ):ℝ:=T3 gs α*(ls α)^4/8*warp gs α R r z N

theorem actual_tower {α r:ℝ}(A:0<α)(r0:0<r)(R z N:ℝ):weak α R r z N=
    N/(16*π^2)*(ls α)^4*physical 2 r (Lt R) z:=by
  unfold weak physical
  simp_rw [actual_term A r0]
  rw [tsum_mul_left]
  ring

theorem actual_probe_match {gs α r:ℝ}(G:0<gs)(A:0<α)(r0:0<r)(R z N:ℝ):
    strong gs α R r z N=weak α R r z N:=by
  rw [actual_tower A r0]
  unfold strong T3 warp C3
  field_simp [G.ne',A.ne',pi_ne_zero] <;>ring

theorem measured_periodic_mean {R r:ℝ}(R0:0<R)(r0:0<r):
    (∫z in (0:ℝ)..Lt R,physical 2 r (Lt R) z)/Lt R=π/(2*r^3*Lt R):=by
  have L0:0<Lt R:=by unfold Lt;positivity
  rw [physical_average (by norm_num) r0 L0,kernel_two_int,show 1-2*(2:ℝ)= -(3:ℝ) by norm_num,Real.rpow_neg r0.le]
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  ring

theorem actual_mean_warp {gs α R r:ℝ}(G:0<gs)(A:0<α)(R0:0<R)(r0:0<r)(N:ℝ):
    (∫z in (0:ℝ)..Lt R,warp gs α R r z N)/Lt R=C4 (gsDual gs α R) α N/r^3:=by
  unfold warp
  rw [intervalIntegral.integral_const_mul,mul_div_assoc,measured_periodic_mean R0 r0]
  unfold C3 C4 gsDual Lt
  field_simp [R0.ne',r0.ne',pi_ne_zero]
  ring_nf
  rw [Real.sq_sqrt A.le] <;> ring

theorem actual_wrapped_tension {gs α R:ℝ}(G:0<gs)(A:0<α)(R0:0<R):
    T4 (gsDual gs α R) α*Ld α R=T3 gs α:=by
  unfold T4 gsDual Ld T3
  field_simp [G.ne',A.ne',R0.ne',pi_ne_zero,(sqrt_pos.mpr A).ne']
  exact (sq_sqrt A.le).symm

theorem actual_Wilson_average {α R r:ℝ}(A:0<α)(R0:0<R)(r0:0<r)(N:ℝ):
    ((∫z in (0:ℝ)..Lt R,weak α R r z N)/Lt R)/Ld α R=N/(64*π^2*(r/ls α)^3):=by
  simp_rw [actual_tower A r0]
  rw [intervalIntegral.integral_const_mul,mul_div_assoc,measured_periodic_mean R0 r0]
  unfold Ld Lt ls
  field_simp [A.ne',R0.ne',r0.ne',pi_ne_zero] <;>ring

def weak5(M N:ℝ):ℝ:=N/(16*π^2)*(∫k:ℝ,kernel 2 M k)/(2*π)
theorem actual_5d_loop {M:ℝ}(M0:0<M)(N:ℝ):weak5 M N=N/(64*π^2*M^3):=by
  unfold weak5
  rw [kernel_integral 2 M0,kernel_two_int,show 1-2*(2:ℝ)= -(3:ℝ) by norm_num,Real.rpow_neg M0.le]
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp [M0.ne',pi_ne_zero] <;>ring

def strong5(gs α r N:ℝ):ℝ:=T4 gs α*(ls α)^4/8*C4 gs α N/r^3
theorem actual_5d_probe {gs α r:ℝ}(G:0<gs)(A:0<α)(r0:0<r)(N:ℝ):
    strong5 gs α r N=N/(64*π^2*(r/ls α)^3):=by
  unfold strong5 T4 C4 ls
  field_simp [G.ne',A.ne',r0.ne',pi_ne_zero,(sqrt_pos.mpr A).ne'] <;>ring
#print axioms actual_Wilson_mass
#print axioms actual_probe_match
#print axioms actual_mean_warp
#print axioms actual_wrapped_tension
#print axioms actual_Wilson_average
#print axioms actual_5d_loop
#print axioms actual_5d_probe
end AdS5CFT4.Moduli.D3D4PeriodicQuartic
