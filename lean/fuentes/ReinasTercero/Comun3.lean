import ReinasTercero.Comun3C
import ReinasTercero.Comun3D

/-! # Módulo común de las reducciones de c₃

Reúne lo que necesitan a la vez las reducciones de la inversa, de los hilos y los lazos, de las filas
estacionarias y de los diagramas. No demuestra ninguna ley.

* `Comun3A`: cierres de `Regular`, `TablaRegular` y `LineaRegular` en una misma red; lectura de un peso en
  coordenadas divididas por un entero; lectura de un vector de líneas en las casillas; sumas en una región.
* `Comun3B`: la inversa de I + H_n como polinomio normalizado en los cruces y un residuo, con todas las cotas;
  su acción en un vector; n veces el campo de la raíz; la tabla de la raíz cerca del perfil.
* `Comun3C`: el cruce de dos líneas leído en formas enteras cualesquiera; separación por paridades; la suma de
  una tabla y la de un vector de líneas sólo ven la paridad.
* `Comun3D`: el intercambio de las dos hojas de cada familia oblicua conmuta con el operador, y las columnas de
  las líneas extremas son cero. -/
