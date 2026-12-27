import ReinasDiscos.Peso

namespace ReinasDiscos
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasComponentes
open ReinasCoste (Diagrama Tablero Puerto sumasFinitas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {s a g N G j n : ℕ} {K : ℝ} {D : Diagrama} {T : Tablero} {X : Campos T}
open ReinasOperador

theorem pagoPar (h : ℕ) :
    ReinasOperador.marca momento h 1 = momento 0 1 + (h.choose 2:ℝ) := by
  induction h with
  | zero => simp [ReinasOperador.marca]
  | succ h ih =>
    rw [recurrencia,Nat.choose_succ_succ,Nat.choose_one_right]
    rw [ReinasOperador.marca,momentoInicial] at ih
    push_cast
    linarith

theorem vacioUno (h : ℕ) :
    brutoW h 1 = brutoW 0 1 + (h:ℂ)/2 + (h.choose 2:ℂ) := by
  have e := valorUno h
  have f := valorUno 0
  rw [diferenciaW,pagoPar] at e f
  push_cast at e f
  norm_num at f
  linear_combination f - e

/-- El término de una fila se cancela al juntar vacío y marca.
    La única dependencia no constante es el número de pares de filas. -/
theorem conjuntaUno (b : Serie2) (a : ℕ) :
    fondoW b a 1 + marcaWick b a 1 =
      (momento 0 1:ℂ) * transformada b a 0 + transformada b a 2 := by
  rw [marcaWick,add_comm,sub_add_cancel]
  unfold conContacto transformada
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [pagoPar,Nat.choose_zero_right]
  push_cast
  ring

def parteUno (Y : Dos) := dos (fun a _ => lee Y a 1)

theorem leeParte (Y : Dos) (a : ℕ) : lee (parteUno Y) a 0 = lee Y a 1 := by
  rw [parteUno,leeDos]

theorem prodUno (X Y : Dos) (a : ℕ) :
    lee (X*Y) a 1 = lee (parteUno X * Y) a 0 + lee (X * parteUno Y) a 0 := by
  rw [leePor,leePor,leePor,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [estrella,sum_range_succ,sum_range_zero,Nat.sub_self,Nat.sub_zero,
    zero_add,leeParte]
  ring

theorem potUno (X : Dos) (j a : ℕ) :
    lee (X^(j+1)) a 1 = ((j:ℂ)+1)*lee (X^j * parteUno X) a 0 := by
  induction j generalizing a with
  | zero => simp [leeParte]
  | succ j ih =>
    rw [pow_succ X (j+1),prodUno]
    have e : lee (parteUno (X^(j+1))*X) a 0 =
        ((j:ℂ)+1) * lee (X^(j+1)*parteUno X) a 0 := by
      rw [show X^(j+1)*parteUno X = X^j * parteUno X * X by rw [pow_succ];ring]
      rw [leePor,leePor,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [estrella,Nat.zero_add,sum_range_one,leeParte,ih,mul_assoc]
    rw [e]
    push_cast
    ring

theorem logUno (Y : Serie2) (a l : ℕ) :
    lee (logFin (dos Y-1) l) a 1 =
      lee (parteUno (dos Y) * inversoFin Y l) a 0 := by
  rw [logFin,leeFin,inversoFin,mul_sum,leeFin]
  refine sum_congr rfl fun i _ => ?_
  rw [leeFija,potUno,← mul_assoc,lambdaM,div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero i)]
  have eq : (1-dos Y)^i = fija ((-1:ℂ)^i) * (dos Y - 1)^i := by
    rw [map_pow,map_neg,map_one,← mul_pow,neg_one_mul,neg_sub]
  rw [eq,mul_comm (parteUno (dos Y)),mul_assoc,leeFija]
  congr 1
  rw [leePor,leePor]
  refine sum_congr rfl fun j _ => ?_
  simp [estrella,leeParte,ReinasUnica.leeResta,leeUno]

theorem logVacio (Y : Serie2) (l : ℕ) :
    dz (logFin (dos Y-1) l) = aisladoU Y l := by
  rw [logFin,map_sum,aisladoU,inversoFin,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [derivaPot,map_sub,dzUno,sub_zero,neg_sub,mul_comm]

/-- El mismo inverso en la derivada de la parte sin marca y en
    la marca. Esta identidad aún no usa la ley de las inserciones. -/
theorem primitivaUno (Y Z : Serie2) (a l : ℕ) :
    lee (aisladoU Y l) a 1 + ((a:ℂ)+1)*lee (aisladoV Y Z l) (a+1) 1 =
    ((a:ℂ)+1)*(lee (parteUno (dos Y) * inversoFin Y l) (a+1) 0 +
        lee (aisladoV Y Z l) (a+1) 1) := by
  rw [← logVacio,leeD,logUno,mul_add]

def paresDivididos (b : Serie2) (a l : ℕ) : ℂ :=
  ∑ i ∈ range (a+1), transformada b i 2 * lee (inversoFin (fondoW b) l) (a-i) 0

theorem soloPares (b : Serie2) (a l : ℕ) (h : fondoW b 0 0 = 1) (hl : a+1 < l) :
    lee (aisladoU (fondoW b) l) a 1 +
      ((a:ℂ)+1)*lee (aisladoV (fondoW b) (marcaWick b) l) (a+1) 1 =
    ((a:ℂ)+1)*paresDivididos b (a+1) l := by
  rw [primitivaUno]
  congr 1
  have h0 (i : ℕ) : fondoW b i 0 = transformada b i 0 := by
    simp [fondoW,transformada,brutoInicial]
  have H := invFinCerca h l 0 (a+1) hl 0 le_rfl
  rw [leePor,leeUno] at H
  simp only [estrella,Nat.zero_add,sum_range_one,leeDos,Nat.mul_zero,Nat.add_zero,
    Nat.succ_ne_zero,false_and,if_false,h0] at H
  rw [aisladoV,prodUno]
  have z : lee (dos (marcaWick b) * parteUno (inversoFin (fondoW b) l)) (a+1) 0 = 0 := by
    rw [leePor]
    refine sum_eq_zero fun i _ => ?_
    simp [estrella,leeDos,marcaCero]
  rw [z,add_zero,leePor,leePor,← sum_add_distrib]
  simp only [estrella,Nat.zero_add,sum_range_one,leeParte,leeDos,← add_mul,conjuntaUno]
  simp only [add_mul, sum_add_distrib,mul_assoc,← mul_sum]
  rw [H,mul_zero,zero_add]
  rfl

end
end ReinasDiscos
