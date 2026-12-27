import ReinasTramo.Ordenes
import ReinasTramo.Prefijo
namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

theorem techo {M s : ℕ} {q A C : ℝ} (o : Ordenes M s q A C)
    (hM : 0 < M) (hq : 0 < q) (hC : 0 ≤ C) :
    Real.log q - A - 3*(s:ℝ) ≤ ∑ i ∈ range M, (Real.log ((((i:ℝ)+1)/M)^3+C/M) -
        (((M:ℝ)-s)/M)*carga M i) := by
  have hpos (x) (hx : x ∈ o.T) (i : ℕ) (hi : i ≤ M) : 0 < o.d x i := by
    cases i with
    | zero => rw [o.final x hx]; norm_num
    | succ j =>
      rw [o.antes j hi x hx]
      rw [Nat.cast_pos]; exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  refine revela o.T (fun x i => inclina o i (o.a i x)) o.d
    (fun x i => if o.S (o.a i x) then 1 else 0) o.nonempty hq hM hC
    (fun x hx i hi => inclinaPos o hM i _ (o.nuevo i hi x hx)) hpos
    o.final o.inicio (pesoInclinado o hM) o.frecuencia ?_
  intro i hi
  apply le_of_mul_le_mul_right _ (show 0 < (i:ℝ)+1 by positivity)
  have hu := intercambio o.T o.E i (o.a i) (inclina o i) (o.g i) o.d (o.libre i)
    (fun e he => (inclinaPos o hM i e he).le) (o.nuevo i hi)
    (o.sigue i hi) (o.antes i hi) (o.tras i hi)
  exact (hu.trans (precioDisponible o hM i hi)).trans_eq (by ring)

theorem estaticaFinita (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n M s : ℕ) (q A : ℝ), 0 < M → s ≤ M → M ≤ 6*n →
      0 < q → Ordenes M s q A C → q ≤ Real.exp (A+K*(n:ℝ)^(2/3:ℝ)) := by
  obtain ⟨L,hl,h⟩ := costeMixto C hC
  refine ⟨L*6^(2/3:ℝ),by positivity,?_⟩
  intro n M s q A hm hs hn hq o
  have hi := (techo o hm hq hC).trans (h M s hm hs)
  have hle : (M:ℝ)^(2/3:ℝ) ≤ (6:ℝ)^(2/3:ℝ) * (n:ℝ)^(2/3:ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
  rw [← Real.log_le_iff_le_exp hq]
  linarith only [hi,mul_le_mul_of_nonneg_left hle hl]

def Codificacion : Prop :=
  ∀ C c γ b : ℝ, 0 < C → 0 < c → 0 < γ → γ ≤ 1 → 0 < b → b < 1 →
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ), t < n → b*(n:ℝ) ≤ ((n-t:ℕ):ℝ) →
        ∀ z, ParcialLegal π t z → ∀ p, ReinasTrayecto.Perfil π t z p C c γ →
          0 < terminan (filasRuta π t) z →
          ∃ M, 0 < M ∧ n-t ≤ M ∧ M ≤ 6*n ∧
            Nonempty (Ordenes M (n-t) (terminan (filasRuta π t) z) (accion π t z) D)

theorem estaticaPorOrdenes (h : Codificacion) : Estatica := by
  intro C c γ b hC hc hγ hγ' hb hb'
  obtain ⟨D,hd,N,hN⟩ := h C c γ b hC hc hγ hγ' hb hb'
  obtain ⟨K,hk,hK⟩ := estaticaFinita D hd
  refine ⟨K,hk,N,?_⟩
  intro n hn hp π t ht ht' z hz p hP
  by_cases hq : 0 < terminan (filasRuta π t) z
  · obtain ⟨M,hm,hs,hu,⟨o⟩⟩ := hN n hn hp π t ht ht' z hz p hP hq
    exact hK n M (n-t) _ _ hm hs hu hq o
  · exact (not_lt.mp hq).trans (Real.exp_pos _).le

theorem b7 (h : Codificacion) : LeySalidaFis Λlazos :=
  salida (estaticaPorOrdenes h)

end
end ReinasTramo
